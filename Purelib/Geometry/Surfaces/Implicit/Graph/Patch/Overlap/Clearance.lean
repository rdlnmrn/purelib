module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.RoundTrip
-- Read the original outgoing and return cases to identify the checked execution.
-- Read the exact allowance formulas of the retained native and clipped lifts.
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Slice
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-! # Sufficient finite depths inside a common graph region -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box other : Box} {normal otherNormal : Fin 3}
  {point anchor : Fin 3 → Rational}

/-- The original oriented reading at the incoming point has the original absolute residual. -/
private theorem overlapEval_abs (patch : Patch equation box normal) (here : box.Contains point) :
    Fraction.abs (patch.overlapEval here (point normal)) = Fraction.abs (equation.eval point) := by
  let fiber := patch.overlapFiber here
  have value := equation.eval_congr _ _ (patch.fiber_project_point here)
  change Fraction.abs ((patch.tests.secants normal).orientedEval (fiber := fiber)
    patch.orientation (point normal)) = _
  generalize patch.orientation = sign
  cases sign with
  | positive positive =>
    rw [(patch.tests.secants normal).orientedEval_positive (fiber := fiber) positive, value]
  | negative negative =>
    rw [(patch.tests.secants normal).orientedEval_negative (fiber := fiber) negative, value]
    exact abs_neg_direct _

/-- Room inside the same clipped fiber turns a sufficiently small original residual into strict endpoint signs. -/
public theorem overlapEndpointSigns (patch : Patch equation box normal) (here : box.Contains point)
    (there : other.Contains point) {room : Rational} (positive : 0 < room)
    (space : (patch.overlapInterval here there).Contains (point normal - room) ∧
      (patch.overlapInterval here there).Contains (point normal + room))
    (small : Fraction.abs (equation.eval point) < room * patch.orientation.margin) :
    patch.overlapEval here (patch.overlapInterval here there).lower < 0 ∧
      0 < patch.overlapEval here (patch.overlapInterval here there).upper := by
  let interval := patch.overlapInterval here there
  let time := point normal
  let read := patch.overlapEval here
  let secants := patch.tests.secants normal
  have align := patch.overlapInterval_refines here there
  have lo : (box.axis normal).Contains interval.lower := ⟨align.1, interval.valid.trans align.2⟩
  have hi : (box.axis normal).Contains interval.upper := ⟨align.1.trans interval.valid, align.2⟩
  have firstDist : room ≤ time - interval.lower := by
    have bound := Arithmetic.sub_le_sub_left_direct space.1.1 time
    exact (show room = time - (time - room) by ring1).trans_le bound
  have lastDist : room ≤ interval.upper - time := by
    have bound := Arithmetic.sub_le_sub_right_direct space.2.2 time
    exact (show room = time + room - time by ring1).trans_le bound
  have firstGap := oriented_gap_floor (fiber := patch.overlapFiber here) secants patch.orientation
    lo (here normal) (Arithmetic.le_of_sub_nonneg_direct (positive.le.trans firstDist))
  have lastGap := oriented_gap_floor (fiber := patch.overlapFiber here) secants patch.orientation
    (here normal) hi (Arithmetic.le_of_sub_nonneg_direct (positive.le.trans lastDist))
  have firstPay := (Arithmetic.mul_le_mul_of_nonneg_right_direct firstDist
    patch.orientation.margin_pos.le).trans firstGap
  have lastPay := (Arithmetic.mul_le_mul_of_nonneg_right_direct lastDist
    patch.orientation.margin_pos.le).trans lastGap
  have value := patch.overlapEval_abs here
  have first : read time < read time - read interval.lower :=
    ((Basic.le_max_left (read time) (-read time)).trans_eq value).trans_lt (small.trans_le firstPay)
  have last : -read time < read interval.upper - read time :=
    ((Basic.le_max_right (read time) (-read time)).trans_eq value).trans_lt (small.trans_le lastPay)
  have firstSigned := (Basic.lt_iff_zero_lt_sub _ _).mp first
  have lastSigned := (Basic.lt_iff_zero_lt_sub _ _).mp last
  refine ⟨?_, lastSigned.trans_eq (by ring1)⟩
  have negative : 0 < -read interval.lower := firstSigned.trans_eq (by ring1)
  have sign := Arithmetic.neg_lt_neg_direct negative
  rw [neg_neg, neg_zero] at sign
  exact sign

set_option genInjectivity false in
/-- Certified room around a common rational observation in both original graph normal coordinates.

Only the two directions changed by the transition require room. The
radius is one eighth of the guaranteed distance to every corresponding
wall, and the original residual is paid by that radius and both original
strict secant margins.
-/
public structure Clearance (first : Patch equation box normal) (last : Patch equation other otherNormal)
    (_here : box.Contains anchor) (_there : other.Contains anchor) where
  /-- One eighth of the common wall clearance used in the finite requests. -/
  radius : Rational
  /-- The retained quantitative radius is strictly positive. -/
  radius_pos : 0 < radius
  /-- The original lower and upper walls of both boxes leave room at both selected normal axes. -/
  room : ∀ axis, axis = normal ∨ axis = otherNormal →
    (box.axis axis).Contains (anchor axis - 8 * radius) ∧
      (box.axis axis).Contains (anchor axis + 8 * radius) ∧
      (other.axis axis).Contains (anchor axis - 8 * radius) ∧
      (other.axis axis).Contains (anchor axis + 8 * radius)
  /-- The original polynomial at the same rational observation has a paid residual. -/
  small : Fraction.abs (equation.eval anchor) ≤ min first.orientation.margin last.orientation.margin * radius

namespace Clearance

variable {first : Patch equation box normal} {last : Patch equation other otherNormal}
  {here : box.Contains anchor} {there : other.Contains anchor}

/-- The common positive floor is a lower bound for both original normal secants. -/
private def floor (_saved : Clearance first last here there) : Rational :=
  min first.orientation.margin last.orientation.margin

/-- Both original graph normals have positive retained margins. -/
private theorem floor_pos (saved : Clearance first last here there) : 0 < saved.floor :=
  Basic.lt_min first.orientation.margin_pos last.orientation.margin_pos

/-- Request the original dyadic normal width at a scale paying both movement and residual. -/
private def depthFor {chartBox : Box} {axis : Fin 3} (patch : Patch equation chartBox axis)
    (radius floor : Rational) : Nat :=
  let ceiling := (patch.tests.secants axis).range.magnitude
  Depth.rateDepth (1 / 2) (chartBox.axis axis).width (min radius (floor * radius / (ceiling + 1)))

/-- The finite original depth needed before the first chart's common sample is sent across. -/
public def firstDepth (saved : Clearance first last here there) : Nat :=
  depthFor first saved.radius saved.floor

/-- The finite original depth needed before the second chart's sample is sent back. -/
public def middleDepth (saved : Clearance first last here there) : Nat :=
  depthFor last saved.radius saved.floor

/-- A computed normal depth pays the actual clipped residual and every coordinate movement. -/
private theorem sample_payments {patch : Patch equation box normal} {atFirst : box.Contains point}
    {atLast : other.Contains point} {crossing : SliceCrossing patch atFirst atLast}
    {radius floor : Rational} (radiusPositive : 0 < radius) (floorPositive : 0 < floor)
    (floorBound : floor ≤ patch.orientation.margin)
    (small : Fraction.abs (equation.eval point) ≤ floor * radius)
    {depth : Nat} (later : depthFor patch radius floor ≤ depth) (sample : SliceSample crossing depth) :
    sample.residual ≤ floor * radius ∧
      ∀ axis, Fraction.abs (sample.point axis - point axis) ≤ 3 * radius := by
  let slope := (patch.tests.secants normal).range
  let ceiling := slope.magnitude
  let width := (1 / 2 : Rational) ^ depth * (box.axis normal).width
  let tolerance := min radius (floor * radius / (ceiling + 1))
  have zeroHalf : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  have normNonnegative := (box.axis normal).width_nonneg
  have onePositive : (0 : Rational) < 1 := by decide +kernel
  have ceilingPositive : 0 < ceiling + 1 := by
    have added := Arithmetic.add_lt_add_left_direct onePositive ceiling
    rw [show ceiling + 0 = ceiling by ring1] at added
    exact slope.magnitude_nonneg.trans_lt added
  have tolerancePositive := Basic.lt_min radiusPositive
    (Field.div_pos_direct (Arithmetic.mul_pos_direct floorPositive radiusPositive) ceilingPositive)
  have widthPay : width ≤ tolerance :=
    Depth.rateDepth_tail zeroHalf (by decide +kernel) normNonnegative tolerancePositive depth later
  have radiusPay : width ≤ radius := widthPay.trans (Basic.min_le_left _ _)
  have slopePay : width ≤ floor * radius / (ceiling + 1) := widthPay.trans (Basic.min_le_right _ _)
  have interval := patch.overlapInterval_refines atFirst atLast
  have initialWidth : (patch.overlapInterval atFirst atLast).width ≤ (box.axis normal).width :=
    Arithmetic.sub_le_sub_direct interval.2 interval.1
  have clippedWidth : sample.bracket.interval.width ≤ width := by
    rw [sample.width_eq]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct initialWidth
      (Arithmetic.pow_nonneg_direct zeroHalf depth)
  have chosen := (Field.le_div_iff_pos ceilingPositive).mp slopePay
  have ceilingLe : ceiling ≤ ceiling + 1 :=
    (show ceiling = ceiling + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (show ceiling ≤ ceiling from le_rfl) onePositive.le)
  have residualPay : sample.residual ≤ floor * radius := by
    calc
      _ ≤ ceiling * sample.bracket.interval.width := sample.residual_le
      _ ≤ (ceiling + 1) * sample.bracket.interval.width :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct ceilingLe sample.bracket.interval.width_nonneg
      _ ≤ (ceiling + 1) * width :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct clippedWidth ceilingPositive.le
      _ = width * (ceiling + 1) := by ring1
      _ ≤ _ := chosen
  refine ⟨residualPay, ?_⟩
  intro axis
  by_cases along : axis = normal
  · subst axis
    have clippedPay : max width sample.bracket.interval.width ≤ radius :=
      Basic.max_le radiusPay (clippedWidth.trans radiusPay)
    have padding : floor * radius / patch.orientation.margin ≤ radius := by
      apply (Field.div_le_iff_pos patch.orientation.margin_pos).mpr
      exact (Arithmetic.mul_le_mul_of_nonneg_right_direct floorBound radiusPositive.le).trans_eq (by ring1)
    have gap := sample.gap_to_anchor_le small normal
    unfold SliceSample.nativeAllowance liftAtAllowance at gap
    rw [ite_eq_left rfl, ite_eq_left rfl] at gap
    exact gap.trans ((Arithmetic.add_le_add_direct clippedPay (Arithmetic.add_le_add_direct radiusPay padding)).trans_eq
      (by ring1))
  · rw [sample.point_transverse axis along, sub_self]
    have zero : Fraction.abs (0 : Rational) = 0 := by decide +kernel
    exact zero.trans_le (Arithmetic.mul_nonneg_direct (by decide +kernel) radiusPositive.le)

/-- A coordinate within six radii of the retained anchor still has two radii of room. -/
private theorem axis_room {bounds : Bounds} {start finish radius : Rational}
    (positive : 0 < radius) (before : bounds.Contains (start - 8 * radius))
    (after : bounds.Contains (start + 8 * radius)) (paid : Fraction.abs (finish - start) ≤ 6 * radius) :
    bounds.Contains (finish - 2 * radius) ∧ bounds.Contains (finish + 2 * radius) := by
  have backward : -(finish - start) ≤ 6 * radius := (Basic.le_max_right _ _).trans paid
  have forward : finish - start ≤ 6 * radius := (Basic.le_max_left _ _).trans paid
  have lower : start - 8 * radius ≤ finish - 2 * radius := by
    have shifted := Arithmetic.add_le_add_right_direct backward (finish - 8 * radius)
    exact (show start - 8 * radius = -(finish - start) + (finish - 8 * radius) by ring1).trans_le
      (shifted.trans_eq (by ring1))
  have upper : finish + 2 * radius ≤ start + 8 * radius := by
    have shifted := Arithmetic.add_le_add_right_direct forward (start + 2 * radius)
    exact (show finish + 2 * radius = finish - start + (start + 2 * radius) by ring1).trans_le
      (shifted.trans_eq (by ring1))
  have ordered : finish - 2 * radius ≤ finish + 2 * radius := by
    apply Arithmetic.le_of_sub_nonneg_direct
    rw [show finish + 2 * radius - (finish - 2 * radius) = 4 * radius by ring1]
    exact Arithmetic.mul_nonneg_direct (by decide +kernel) positive.le
  exact ⟨⟨before.1.trans lower, ordered.trans (upper.trans after.2)⟩,
    ⟨(before.1.trans lower).trans ordered, upper.trans after.2⟩⟩

/-- The two original walls still contain both offset samples along either selected normal. -/
private theorem room_for (saved : Clearance first last here there) (axis : Fin 3)
    (active : axis = normal ∨ axis = otherNormal) (paid : Fraction.abs (point axis - anchor axis) ≤ 6 * saved.radius) :
    ((box.axis axis).Contains (point axis - 2 * saved.radius) ∧
      (box.axis axis).Contains (point axis + 2 * saved.radius)) ∧
    ((other.axis axis).Contains (point axis - 2 * saved.radius) ∧
      (other.axis axis).Contains (point axis + 2 * saved.radius)) :=
  let walls := saved.room axis active
  ⟨axis_room saved.radius_pos walls.1 walls.2.1 paid,
    axis_room saved.radius_pos walls.2.2.1 walls.2.2.2 paid⟩

/-- The original residual payment is strictly smaller than the secant variation across two radii. -/
private theorem strict_residual (saved : Clearance first last here there) {margin : Rational}
    (bounded : saved.floor ≤ margin) (small : Fraction.abs (equation.eval point) ≤ saved.floor * saved.radius) :
    Fraction.abs (equation.eval point) < 2 * saved.radius * margin := by
  have marginPositive := saved.floor_pos.trans_le bounded
  have extra : saved.radius < 2 * saved.radius := by
    have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct
      (by decide +kernel : (1 : Rational) < 2) saved.radius_pos
    exact (show saved.radius = 1 * saved.radius by ring1).trans_lt scaled
  calc
    _ ≤ saved.floor * saved.radius := small
    _ ≤ margin * saved.radius := Arithmetic.mul_le_mul_of_nonneg_right_direct bounded saved.radius_pos.le
    _ = saved.radius * margin := by ring1
    _ < _ := Arithmetic.mul_lt_mul_of_pos_right_direct extra marginPositive

/-- With the original residual paid, the first chart's actual clipped endpoints still have strict signs. -/
private theorem first_signs (saved : Clearance first last here there) (inFirst : box.Contains point)
    (inLast : other.Contains point) (paid : Fraction.abs (point normal - anchor normal) ≤ 6 * saved.radius)
    (small : Fraction.abs (equation.eval point) ≤ saved.floor * saved.radius) :
    first.overlapEval inFirst (first.overlapInterval inFirst inLast).lower < 0 ∧
      0 < first.overlapEval inFirst (first.overlapInterval inFirst inLast).upper := by
  have room := saved.room_for normal (.inl rfl) paid
  have read := first.overlapInterval_clock inFirst inLast
  exact first.overlapEndpointSigns inFirst inLast
    (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) saved.radius_pos)
    ⟨(read _).mpr ⟨room.1.1, room.2.1⟩, (read _).mpr ⟨room.1.2, room.2.2⟩⟩
    (saved.strict_residual (Basic.min_le_left _ _) small)

/-- With the original residual paid, the other chart's actual clipped endpoints still have strict signs. -/
private theorem last_signs (saved : Clearance first last here there) (inFirst : box.Contains point)
    (inLast : other.Contains point) (paid : Fraction.abs (point otherNormal - anchor otherNormal) ≤ 6 * saved.radius)
    (small : Fraction.abs (equation.eval point) ≤ saved.floor * saved.radius) :
    last.overlapEval inLast (last.overlapInterval inLast inFirst).lower < 0 ∧
      0 < last.overlapEval inLast (last.overlapInterval inLast inFirst).upper := by
  have room := saved.room_for otherNormal (.inr rfl) paid
  have read := last.overlapInterval_clock inLast inFirst
  exact last.overlapEndpointSigns inLast inFirst
    (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) saved.radius_pos)
    ⟨(read _).mpr ⟨room.2.1, room.1.1⟩, (read _).mpr ⟨room.2.2, room.1.2⟩⟩
    (saved.strict_residual (Basic.min_le_right _ _) small)

/-- The checked original common slice at the retained anchor has an admitted first crossing. -/
public def initial (saved : Clearance first last here there) :
    {crossing : SliceCrossing first here there // first.inspectOverlapSlice here there = .crossing crossing} := by
  have paid : Fraction.abs (anchor normal - anchor normal) ≤ 6 * saved.radius := by
    rw [sub_self]
    have zero : Fraction.abs (0 : Rational) = 0 := by decide +kernel
    exact zero.trans_le (Arithmetic.mul_nonneg_direct (by decide +kernel) saved.radius_pos.le)
  have signs := saved.first_signs here there paid saved.small
  cases found : first.inspectOverlapSlice here there with
  | crossing crossing => exact ⟨crossing, rfl⟩
  | positive lower _ => exact (lower.2 signs.1.le).elim
  | negative upper _ => exact (upper.2 signs.2.le).elim

/-- A sum of two paid three-radius movements stays within the six-radius wall allowance. -/
private theorem movement_add {start middle finish radius : Rational}
    (first : Fraction.abs (middle - start) ≤ 3 * radius) (last : Fraction.abs (finish - middle) ≤ 3 * radius) :
    Fraction.abs (finish - start) ≤ 6 * radius := by
  have sum := abs_add_le_direct (finish - middle) (middle - start)
  rw [show finish - middle + (middle - start) = finish - start by ring1] at sum
  exact sum.trans ((Arithmetic.add_le_add_direct last first).trans_eq (by ring1))

/-- Use the actual first and middle depths computed from the original secant margins and wall clearance. -/
public def run (saved : Clearance first last here there) (source : SliceCrossing first here there)
    (returnDepth : Nat) : SliceSample.RoundTrip (source.sample saved.firstDepth) last saved.middleDepth returnDepth :=
  (source.sample saved.firstDepth).roundTrip last saved.middleDepth returnDepth

/-- Both original clipped transition checks succeed at every pair of depths beyond the computed requests.

The proof uses the first and middle retained brackets to pay their exact
residuals and spatial motions. Six radii suffice for both motions against
eight radii of common-wall room, so the second and return inspections
observe strictly opposite signs before they refine.
-/
public theorem returned_of_depths (saved : Clearance first last here there) (initial : SliceCrossing first here there)
    {firstDepth middleDepth : Nat} (firstEnough : saved.firstDepth ≤ firstDepth)
    (middleEnough : saved.middleDepth ≤ middleDepth) (returnDepth : Nat) :
    ((initial.sample firstDepth).roundTrip last middleDepth returnDepth).Returned := by
  let source := initial.sample firstDepth
  have firstPay := sample_payments saved.radius_pos saved.floor_pos (Basic.min_le_left _ _)
    saved.small firstEnough source
  have outMove : Fraction.abs (source.point otherNormal - anchor otherNormal) ≤ 6 * saved.radius := by
    have more := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (3 : Rational) ≤ 6)
      saved.radius_pos.le
    exact (firstPay.2 otherNormal).trans more
  have signs := saved.last_signs source.inside.1 source.inside.2 outMove
    (source.residual_eq ▸ firstPay.1)
  obtain ⟨outgoing, readsOutgoing⟩ := last.inspectOverlapSlice_crossing_of_signs source.inside.2 source.inside.1 signs
  unfold SliceSample.roundTrip
  cases inspected : last.inspectOverlapStep (initial.sample firstDepth).inside.2
      (initial.sample firstDepth).inside.1 middleDepth with
  | refused attempt reads missing => exact (missing outgoing (reads.symm.trans readsOutgoing)).elim
  | crossed crossing reads middle =>
    dsimp only
    have middlePay := sample_payments saved.radius_pos saved.floor_pos (Basic.min_le_right _ _)
      (source.residual_eq ▸ firstPay.1) middleEnough middle
    have backMove := movement_add (firstPay.2 normal) (middlePay.2 normal)
    have signs := saved.first_signs middle.inside.2 middle.inside.1 backMove (middle.residual_eq ▸ middlePay.1)
    obtain ⟨back, readsBack⟩ := first.inspectOverlapSlice_crossing_of_signs middle.inside.2 middle.inside.1 signs
    cases checked : first.inspectOverlapStep middle.inside.2 middle.inside.1 returnDepth with
    | refused attempt reads missing => exact (missing back (reads.symm.trans readsBack)).elim
    | crossed result reads returned =>
      change True
      exact True.intro

/-- Running the original checker with the computed depths returns an admitted sample. -/
public theorem run_returned (saved : Clearance first last here there) (initial : SliceCrossing first here there)
    (returnDepth : Nat) : (saved.run initial returnDepth).Returned :=
  saved.returned_of_depths initial (Nat.le_refl _) (Nat.le_refl _) returnDepth

end Clearance

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
