module

public import Purelib.Geometry.Rational.Box.Subdivision.Exterior
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Plane.Metric.Direction
public import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Algebra.Group.Negation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Physical turning at a subdivided regular atlas side -/

namespace Purelib.Geometry.Rational.Box

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical add_re add_im mul_re mul_im sub_re sub_im)
open Purelib.Data.Gaussian.Cast
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (scale transform transform_nonzero transform_scale)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- Write the same original parameter or velocity in the real plane coordinates owned by the map. -/
private def planePoint (point : Canonical) : Point Rational := ⟨point.re, point.im⟩

/-- Gaussian multiplication by a real scalar matches plane-vector scaling. -/
private theorem planePoint_scale (factor : Rational) (vector : Canonical) :
    planePoint (⟨factor, 0⟩ * vector) = scale factor (planePoint vector) := by
  apply Point.ext <;> simp only [planePoint, mul_re, mul_im, scale] <;> ring1

/-- A nonzero native vector retains its nonzero plane coordinates. -/
private theorem planePoint_nonzero {vector : Canonical} (nonzero : vector ≠ 0) :
    planePoint vector ≠ ⟨0, 0⟩ :=
  fun zero => nonzero (Basic.ext (congrArg Point.x zero) (congrArg Point.y zero))

/-- Positive rescaling retains the nonzero original vector. -/
private theorem scale_ne_zero (factor : Rational) (positive : 0 < factor) {vector : Point Rational}
    (nonzero : vector ≠ ⟨0, 0⟩) : scale factor vector ≠ ⟨0, 0⟩ := by
  intro zero
  have first : factor * vector.x = 0 := congrArg Point.x zero
  have last : factor * vector.y = 0 := congrArg Point.y zero
  exact nonzero (Point.ext
    (Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left positive.ne' first)
    (Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left positive.ne' last))

/-- The original chart sends two positive native scalings to the same regular metric direction. -/
private theorem chartTurn_zero {map : RationalMap} (expressions : RationalMap.Expressions map)
    (joint u v : Canonical) (admitted : expressions.Admitted ⟨joint.re, joint.im⟩)
    (metric : Point Rational → Gram Rational) (positive : (metric (map.eval ⟨joint.re, joint.im⟩)).Positive)
    (axis : Canonical) {firstFactor lastFactor : Rational}
    (axisNonzero : axis ≠ 0) (firstPositive : 0 < firstFactor) (lastPositive : 0 < lastFactor)
    (firstNative : u = ⟨firstFactor, 0⟩ * axis) (lastNative : v = ⟨lastFactor, 0⟩ * axis) :
    let differential := RationalMap.Differential.ofPoint expressions ⟨joint.re, joint.im⟩ admitted
    let before := transform differential.jacobian ⟨u.re, u.im⟩
    let after := transform differential.jacobian ⟨v.re, v.im⟩
    let form := metric (map.eval ⟨joint.re, joint.im⟩)
    ∃ incoming : before ≠ ⟨0, 0⟩, ∃ outgoing : after ≠ ⟨0, 0⟩,
      Lifted.positiveTurn positive.2 (form.direction positive before after incoming outgoing) =
        Lifted.zero positive.2 := by
  intro differential before after form
  let physicalAxis := transform differential.jacobian (planePoint axis)
  have axisNonzeroPhysical : physicalAxis ≠ ⟨0, 0⟩ :=
    transform_nonzero differential.invertible _ (planePoint_nonzero axisNonzero)
  have firstRead : before = scale firstFactor physicalAxis := by
    change transform differential.jacobian (planePoint u) = _
    exact (congrArg (fun vector => transform differential.jacobian (planePoint vector)) firstNative).trans
      ((congrArg (transform differential.jacobian) (planePoint_scale firstFactor axis)).trans
        (transform_scale _ _ _))
  have lastRead : after = scale lastFactor physicalAxis := by
    change transform differential.jacobian (planePoint v) = _
    exact (congrArg (fun vector => transform differential.jacobian (planePoint vector)) lastNative).trans
      ((congrArg (transform differential.jacobian) (planePoint_scale lastFactor axis)).trans (transform_scale _ _ _))
  have firstNonzero := scale_ne_zero firstFactor firstPositive axisNonzeroPhysical
  have lastNonzero := scale_ne_zero lastFactor lastPositive axisNonzeroPhysical
  refine ⟨fun zero => firstNonzero (firstRead.symm.trans zero), fun zero => lastNonzero (lastRead.symm.trans zero), ?_⟩
  have direction :=
    (form.direction_scale positive physicalAxis physicalAxis axisNonzeroPhysical axisNonzeroPhysical
      firstPositive lastPositive firstNonzero lastNonzero).trans (form.direction_self positive _ axisNonzeroPhysical)
  have readSame : form.direction positive before after
      (fun zero => firstNonzero (firstRead.symm.trans zero)) (fun zero => lastNonzero (lastRead.symm.trans zero)) =
      Direction.one := by
    apply Direction.ext
    change Direction.normalizedPair (form.turn before after) = Direction.one.value
    rw [firstRead, lastRead]
    exact congrArg Direction.value direction
  exact congrArg (Lifted.positiveTurn positive.2) readSame

/-- A proper box side uses a positive multiple of its original directed coordinate axis. -/
private theorem sideAxis (side : Fin 4) :
    ∃ axis : Canonical, axis ≠ 0 ∧ ∀ box : Box, box.Proper →
      ∃ factor : Rational, 0 < factor ∧ box.sideVector side = ⟨factor, 0⟩ * axis := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) side
  · refine ⟨⟨1, 0⟩, by decide +kernel, fun box proper => ⟨box.xUpper - box.xLower,
      Arithmetic.sub_pos_direct proper.1, ?_⟩⟩
    change ((⟨box.xUpper, box.yLower⟩ : Canonical) - ⟨box.xLower, box.yLower⟩) =
      (⟨box.xUpper - box.xLower, 0⟩ : Canonical) * ⟨1, 0⟩
    apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1
  · refine ⟨⟨0, 1⟩, by decide +kernel, fun box proper => ⟨box.yUpper - box.yLower,
      Arithmetic.sub_pos_direct proper.2, ?_⟩⟩
    change ((⟨box.xUpper, box.yUpper⟩ : Canonical) - ⟨box.xUpper, box.yLower⟩) =
      (⟨box.yUpper - box.yLower, 0⟩ : Canonical) * ⟨0, 1⟩
    apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1
  · refine ⟨⟨-1, 0⟩, by decide +kernel, fun box proper => ⟨box.xUpper - box.xLower,
      Arithmetic.sub_pos_direct proper.1, ?_⟩⟩
    change ((⟨box.xLower, box.yUpper⟩ : Canonical) - ⟨box.xUpper, box.yUpper⟩) =
      (⟨box.xUpper - box.xLower, 0⟩ : Canonical) * ⟨-1, 0⟩
    apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1
  · refine ⟨⟨0, -1⟩, by decide +kernel, fun box proper => ⟨box.yUpper - box.yLower,
      Arithmetic.sub_pos_direct proper.2, ?_⟩⟩
    change ((⟨box.xLower, box.yLower⟩ : Canonical) - ⟨box.xLower, box.yUpper⟩) =
      (⟨box.yUpper - box.yLower, 0⟩ : Canonical) * ⟨0, -1⟩
    apply Basic.ext <;> simp only [sub_re, sub_im, mul_re, mul_im] <;> ring1

/-- The signed velocity of a proper box side remains nonzero through the original chart at the point. -/
private theorem sideVelocity_nonzero {map : RationalMap} {expressions : RationalMap.Expressions map}
    {point : Point Rational} {admitted : expressions.Admitted point}
    (differential : RationalMap.Differential expressions point admitted)
    (box : Box) (side : Fin 4) (proper : box.Proper) :
    transform differential.jacobian (planePoint (box.sideVector side)) ≠ ⟨0, 0⟩ := by
  obtain ⟨axis, nonzero, read⟩ := sideAxis side
  obtain ⟨factor, positive, vector⟩ := read box proper
  have scaled := scale_ne_zero factor positive (planePoint_nonzero nonzero)
  apply transform_nonzero differential.invertible
  rw [vector, planePoint_scale]
  exact scaled

/-- The signed metric turn for two chosen directed box sides at the same original chart point.

The Jacobian transforms each side's actual native displacement. The same
Gram form at the physical image supplies the two-ray normalization.
-/
public def sideTurnAt (first last : Box) (incoming outgoing : Fin 4)
    (firstProper : first.Proper) (lastProper : last.Proper) {map : RationalMap}
    (expressions : RationalMap.Expressions map) (joint : Canonical)
    (admitted : expressions.Admitted ⟨joint.re, joint.im⟩)
    (metric : Point Rational → Gram Rational) (positive : (metric (map.eval ⟨joint.re, joint.im⟩)).Positive) :
    Lifted (metric (map.eval ⟨joint.re, joint.im⟩)).determinant :=
  let differential := RationalMap.Differential.ofPoint expressions ⟨joint.re, joint.im⟩ admitted
  let before := transform differential.jacobian (planePoint (first.sideVector incoming))
  let after := transform differential.jacobian (planePoint (last.sideVector outgoing))
  let form := metric differential.image
  Lifted.positiveTurn positive.2 (form.direction positive before after
    (sideVelocity_nonzero differential first incoming firstProper)
    (sideVelocity_nonzero differential last outgoing lastProper))

/-- Replacing either side by a proper piece with the same directed side code preserves the chart turn.

The two rays can have different codes. Both pairs are measured using the
same original Jacobian and metric at the supplied point.
-/
public theorem sideTurnAt_eq (parent first last : Box) (incoming outgoing : Fin 4)
    (parentProper : parent.Proper) (firstProper : first.Proper) (lastProper : last.Proper)
    {map : RationalMap} (expressions : RationalMap.Expressions map) (joint : Canonical)
    (admitted : expressions.Admitted ⟨joint.re, joint.im⟩)
    (metric : Point Rational → Gram Rational) (positive : (metric (map.eval ⟨joint.re, joint.im⟩)).Positive) :
    first.sideTurnAt last incoming outgoing firstProper lastProper expressions joint admitted metric positive =
      parent.sideTurnAt parent incoming outgoing parentProper parentProper expressions joint admitted metric
        positive := by
  let differential := RationalMap.Differential.ofPoint expressions ⟨joint.re, joint.im⟩ admitted
  let form := metric (map.eval ⟨joint.re, joint.im⟩)
  have scaled (side : Fin 4) :
      ∃ axis : Point Rational, axis ≠ ⟨0, 0⟩ ∧ ∀ box : Box, box.Proper →
        ∃ factor : Rational, 0 < factor ∧
          transform differential.jacobian (planePoint (box.sideVector side)) = scale factor axis := by
    obtain ⟨native, nonzero, read⟩ := sideAxis side
    refine ⟨transform differential.jacobian (planePoint native),
      transform_nonzero differential.invertible _ (planePoint_nonzero nonzero), ?_⟩
    intro box proper
    obtain ⟨factor, positive, vector⟩ := read box proper
    exact ⟨factor, positive, by rw [vector, planePoint_scale, transform_scale]⟩
  obtain ⟨left, leftNonzero, leftScale⟩ := scaled incoming
  obtain ⟨right, rightNonzero, rightScale⟩ := scaled outgoing
  have turn (before after : Box) (beforeProper : before.Proper) (afterProper : after.Proper) :
      before.sideTurnAt after incoming outgoing beforeProper afterProper expressions joint admitted metric positive =
        Lifted.positiveTurn positive.2 (form.direction positive left right leftNonzero rightNonzero) := by
    obtain ⟨firstFactor, firstPositive, firstRead⟩ := leftScale before beforeProper
    obtain ⟨lastFactor, lastPositive, lastRead⟩ := rightScale after afterProper
    unfold sideTurnAt
    dsimp only
    apply congrArg (Lifted.positiveTurn positive.2)
    apply Direction.ext
    change Direction.normalizedPair (form.turn
      (transform differential.jacobian (planePoint (before.sideVector incoming)))
      (transform differential.jacobian (planePoint (after.sideVector outgoing)))) =
      Direction.normalizedPair (form.turn left right)
    rw [firstRead, lastRead]
    exact congrArg Direction.value (form.direction_scale positive left right leftNonzero rightNonzero
      firstPositive lastPositive (scale_ne_zero _ firstPositive leftNonzero)
      (scale_ne_zero _ lastPositive rightNonzero))
  exact (turn first last firstProper lastProper).trans (turn parent parent parentProper parentProper).symm

/-- Two proper boxes have zero metric turn between corresponding directed sides at an admitted point.

If the first side ends where the second starts, evaluating at that common
point gives the turn of the joined original chart arcs. They share the
same derivative and each velocity follows its own positive clock length.
-/
public theorem sideTurn_zero_at (first last : Box) (side : Fin 4)
    (firstProper : first.Proper) (lastProper : last.Proper) {map : RationalMap}
    (expressions : RationalMap.Expressions map) (joint : Canonical)
    (admitted : expressions.Admitted ⟨joint.re, joint.im⟩)
    (metric : Point Rational → Gram Rational) (positive : (metric (map.eval ⟨joint.re, joint.im⟩)).Positive) :
    let differential := RationalMap.Differential.ofPoint expressions ⟨joint.re, joint.im⟩ admitted
    let u := first.sideVector side
    let v := last.sideVector side
    let before := transform differential.jacobian ⟨u.re, u.im⟩
    let after := transform differential.jacobian ⟨v.re, v.im⟩
    let form := metric (map.eval ⟨joint.re, joint.im⟩)
    ∃ incoming : before ≠ ⟨0, 0⟩, ∃ outgoing : after ≠ ⟨0, 0⟩,
      Lifted.positiveTurn positive.2 (form.direction positive before after incoming outgoing) =
        Lifted.zero positive.2 := by
  obtain ⟨axis, nonzero, read⟩ := sideAxis side
  obtain ⟨firstFactor, firstPositive, firstRead⟩ := read first firstProper
  obtain ⟨lastFactor, lastPositive, lastRead⟩ := read last lastProper
  exact chartTurn_zero expressions joint _ _ admitted metric positive axis nonzero firstPositive lastPositive
    firstRead lastRead

/-- A directed side displacement scales its original velocity by the exact elapsed time. -/
private theorem sidePoint_sub (box : Box) (side : Fin 4) (first last : Rational) :
    box.sidePoint side last - box.sidePoint side first = ⟨last - first, 0⟩ * box.sideVector side := by
  apply Basic.ext
  · simp only [sidePoint, sideVector, line, sub_re, add_re, mul_re, ofCoordinate_re, ofCoordinate_im]
    ring1
  · simp only [sidePoint, sideVector, line, sub_im, add_im, mul_im, ofCoordinate_re, ofCoordinate_im]
    ring1

/-- Two timed segments of the same proper original side have zero signed turn in the admitted chart.

Both supplied displacements read the same original clock at three strictly
ordered times. The chart Jacobian sends them to positive multiples of the
original directed tangent at the supplied joint.
-/
public theorem sideClock_turn_zero_at (box : Box) (proper : box.Proper) (side : Fin 4)
    {first middle last : Rational} (leftWidth : first < middle) (rightWidth : middle < last)
    {joint u v : Canonical}
    (leftRead : u = box.sidePoint side middle - box.sidePoint side first)
    (rightRead : v = box.sidePoint side last - box.sidePoint side middle)
    {map : RationalMap} (expressions : RationalMap.Expressions map)
    (admitted : expressions.Admitted ⟨joint.re, joint.im⟩)
    (metric : Point Rational → Gram Rational)
    (positive : (metric (map.eval ⟨joint.re, joint.im⟩)).Positive) :
    let differential := RationalMap.Differential.ofPoint expressions ⟨joint.re, joint.im⟩ admitted
    let before := transform differential.jacobian ⟨u.re, u.im⟩
    let after := transform differential.jacobian ⟨v.re, v.im⟩
    let form := metric (map.eval ⟨joint.re, joint.im⟩)
    ∃ incoming : before ≠ ⟨0, 0⟩, ∃ outgoing : after ≠ ⟨0, 0⟩,
      Lifted.positiveTurn positive.2 (form.direction positive before after incoming outgoing) =
        Lifted.zero positive.2 := by
  obtain ⟨axis, axisNonzero, read⟩ := sideAxis side
  obtain ⟨factor, factorPositive, vector⟩ := read box proper
  have nonzero : box.sideVector side ≠ 0 := by
    intro zero
    have scaled := scale_ne_zero factor factorPositive (planePoint_nonzero axisNonzero)
    have mapped := congrArg planePoint (vector.symm.trans zero)
    exact scaled ((planePoint_scale factor axis).symm.trans mapped)
  exact chartTurn_zero expressions joint u v admitted metric positive (box.sideVector side) nonzero
    (Arithmetic.sub_pos_direct leftWidth) (Arithmetic.sub_pos_direct rightWidth)
    (leftRead.trans (box.sidePoint_sub side first middle)) (rightRead.trans (box.sidePoint_sub side middle last))

namespace CoordinateCut

/-- The original chart's physical exterior join from a regular interior cut has zero signed turn.

Both actual child side velocities use the same original Jacobian at their
common native endpoint. Positive clock lengths preserve their common
physical direction in the metric at that point.
-/
public theorem splitPieces_turn_zero {box : Box} (cut : CoordinateCut box) (interior : cut.Interior)
    (side : Fin 2) {map : RationalMap} (expressions : RationalMap.Expressions map)
    (admitted : let joint := cut.splitJoint side; expressions.Admitted ⟨joint.re, joint.im⟩)
    (metric : Point Rational → Gram Rational)
    (positive : let joint := cut.splitJoint side; (metric (map.eval ⟨joint.re, joint.im⟩)).Positive) :
    let first := (cut.splitPieces side).1
    let last := (cut.splitPieces side).2
    let joint := cut.splitJoint side
    let differential := RationalMap.Differential.ofPoint expressions ⟨joint.re, joint.im⟩ admitted
    let u := (cut.child first.1).sideVector first.2
    let v := (cut.child last.1).sideVector last.2
    let before := transform differential.jacobian ⟨u.re, u.im⟩
    let after := transform differential.jacobian ⟨v.re, v.im⟩
    let form := metric (map.eval ⟨joint.re, joint.im⟩)
    ∃ incoming : before ≠ ⟨0, 0⟩, ∃ outgoing : after ≠ ⟨0, 0⟩,
      Lifted.positiveTurn positive.2 (form.direction positive before after incoming outgoing) =
        Lifted.zero positive.2 := by
  intro first last joint differential u v before after form
  obtain ⟨axis, firstFactor, lastFactor, axisNonzero, firstPositive, lastPositive, firstNative, lastNative⟩ :=
    cut.splitPieces_velocities interior side
  exact chartTurn_zero expressions joint u v admitted metric positive axis axisNonzero firstPositive lastPositive
    firstNative lastNative

end CoordinateCut
end Purelib.Geometry.Rational.Box
