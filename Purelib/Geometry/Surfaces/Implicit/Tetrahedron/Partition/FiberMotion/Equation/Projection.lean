module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Equation
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment
-- The positional comparison reads the actual original mixed branch of the ambient inverse.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Equation
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
-- The two physical positions use the two retained exact affine clocks.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Inverse
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Tactic.Ring

/-! # Comparison of the actual inverse ambient motion with the exact original linear section -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.FiberLocation

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Location CheckedFaces locate)
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection.Inspection.CrossingAt (readings_eq)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition} {point : Fin 3 → Rational}

/-- The ambient motion reads the same fiber and stored weights from any retained mixed location. -/
private theorem locationMotion_read (located : FiberLocation volume point) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (inside : box.Contains point) (depth : Nat) (axis : Fin 3) :
    let chosen := locate partition proper point inside
    (locationMotion backward volume ready chosen depth).1 axis =
      (crossingMotion backward located.crossing depth).affine
        ((partition.leaves.get located.leaf).tetrahedronCoordinate located.tetrahedron.index axis) := by
  let cell : Location partition point := ⟨located.leaf, located.tetrahedron⟩
  let chosen := locate partition proper point inside
  let inspection := volume.inspectionAt cell
  let row := (partition.leaves.get located.leaf).tetrahedronCoordinate located.tetrahedron.index axis
  change (locationMotion backward volume ready chosen depth).1 axis = _
  rw [locationMotion_eq backward volume ready proper faces chosen cell depth axis]
  unfold locationMotion
  dsimp only
  rw [dite_eq_left located.mixed]
  let actual := crossingAtMixed inspection (ready cell.1 cell.2.index) cell.2.barycentric located.mixed
  exact sumFin_congr (fun vertex =>
    congrArg (fun weight => weight * row vertex) (crossingMotion_agrees backward actual located.crossing depth vertex))

/-- The original exact affine projection is close to the actual inverse motion from the same rational observation.

The original checked fiber pays both the polynomial residual and the
remaining finite bracket width. The stored containing tetrahedron
and the independent location selected by the public inverse agree
because their checked faces have the same physical motion.
-/
public theorem unmovePoint_gap (located : FiberLocation volume point)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (inside : box.Contains point) {residual : Rational} (small : Fraction.abs (equation.eval point) ≤ residual)
    (depth : Nat) (axis : Fin 3) :
    Fraction.abs ((volume.unmovePoint ready proper point inside depth).val axis - located.projectedCoordinate axis) ≤
      (((1 / 2 : Rational) ^ depth + residual / located.attempt.clockFloor) / located.crossing.rootMargin) *
        ((partition.leaves.get located.leaf).axis axis).width := by
  let child := partition.leaves.get located.leaf
  let saved := located.crossing
  let row := child.tetrahedronCoordinate located.tetrahedron.index axis
  let clock := saved.unmovedClock depth saved.time
  let affine := saved.affineClock
  let first := saved.fiber.first.affine row
  let last := saved.fiber.last.affine row
  have smallLocal : Fraction.abs (spatialEval equation (located.tetrahedron.barycentric.position
      (child.tetrahedronVertices located.tetrahedron.index))) ≤ residual := by
    rw [located.tetrahedron.readback, spatialEval_coordinates]
    exact small
  have clockGap := saved.unmovedClock_nearAffine_of_residual smallLocal depth
  have span := (child.axis axis).abs_sub_le_width
    (child.tetrahedron_contains located.tetrahedron.index saved.fiber.last axis)
    (child.tetrahedron_contains located.tetrahedron.index saved.fiber.first axis)
  have moved : (volume.unmovePoint ready proper point inside depth).val axis = (saved.unmove depth).affine row :=
    locationMotion_read located true ready proper faces inside depth axis
  have negative : saved.fiber.first.affine located.readings.value < 0 := by
    rw [readings_eq]
    exact located.admitted.faceSigns.affine_negative saved.fiber
  have positive : 0 < saved.fiber.last.affine located.readings.value := by
    rw [readings_eq]
    exact located.admitted.faceSigns.affine_positive_last saved.fiber
  have projected : located.projectedCoordinate axis = (1 - affine) * first + affine * last := by
    have therefore := located.admitted.faceSigns.linearPointFromReadings_eq_atTime located.tetrahedron.barycentric
      located.mixed located.readings.value located.readings.value_eq negative positive
    change located.linearPoint.val.affine row = _
    rw [located.linearPoint_eq, therefore, saved.fiber.atTime_affine]
    rfl
  have movedAffine : (saved.unmove depth).affine row = (1 - clock) * first + clock * last :=
    saved.fiber.atTime_affine clock (saved.unmovedClock_inside depth).1.le
      (saved.unmovedClock_inside depth).2.le row
  rw [moved, movedAffine, projected, show ((1 - clock) * first + clock * last) -
    ((1 - affine) * first + affine * last) = (clock - affine) * (last - first) by ring1, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_direct clockGap span (Arithmetic.abs_nonneg_direct _)
    ((Arithmetic.abs_nonneg_direct _).trans clockGap)

/-- The forward image of an exact affine zero is within the width of the earlier original root sample.

Both samples are on the same checked fiber: the ambient motion uses
the midpoint of the later signed bracket and the checked section lift
uses the lower endpoint of the earlier signed bracket.
-/
public theorem movePoint_lowerSample_gap (located : FiberLocation volume point)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (faces : CheckedFaces partition)
    (inside : box.Contains point)
    (zero : located.tetrahedron.barycentric.affine located.readings.value = 0)
    {earlier later : Nat} (ordered : earlier ≤ later) (axis : Fin 3) :
    Fraction.abs ((volume.movePoint ready proper point inside later).val axis - located.lowerSample earlier axis) ≤
      (1 / 2 : Rational) ^ earlier * (box.axis axis).width := by
  let child := partition.leaves.get located.leaf
  let saved := located.crossing
  let row := child.tetrahedronCoordinate located.tetrahedron.index axis
  let lower := (saved.rootInterval earlier).lower
  let clock := saved.movedClock later saved.time
  let first := saved.fiber.first.affine row
  let last := saved.fiber.last.affine row
  have clockMid : clock = saved.rootClock later :=
    (congrArg (saved.movedClock later) (saved.time_eq_affine_of_zero zero)).trans (saved.movedClock_affine later)
  have nested := saved.rootInterval_refines ordered
  have clockInside : (saved.rootInterval earlier).Contains clock := by
    rw [clockMid]
    exact ⟨nested.1.trans (Interval.Bisection.lower_le_midpoint _),
      (Interval.Bisection.midpoint_le_upper _).trans nested.2⟩
  have clockGap := (Interval.Bounds.abs_sub_le_width clockInside
    (show (saved.rootInterval earlier).Contains lower from ⟨Basic.le_refl _, (saved.rootInterval earlier).valid⟩)
    ).trans_eq (saved.rootInterval_width earlier)
  have leafAxis := partition.leaf_refines (List.getElem_mem located.leaf.isLt) axis
  have leafWidth : (child.axis axis).width ≤ (box.axis axis).width :=
    Arithmetic.sub_le_sub_direct leafAxis.2 leafAxis.1
  have span := ((child.axis axis).abs_sub_le_width
    (child.tetrahedron_contains located.tetrahedron.index saved.fiber.last axis)
    (child.tetrahedron_contains located.tetrahedron.index saved.fiber.first axis)).trans leafWidth
  have moved : (volume.movePoint ready proper point inside later).val axis = (saved.move later).affine row :=
    locationMotion_read located false ready proper faces inside later axis
  have movedAffine : (saved.move later).affine row = (1 - clock) * first + clock * last :=
    saved.fiber.atTime_affine clock (saved.movedClock_inside later).1.le (saved.movedClock_inside later).2.le row
  have original : located.lowerSample earlier axis = (1 - lower) * first + lower * last := by
    rw [located.lowerSample_eq]
    exact located.admitted.lowerSample_affine located.tetrahedron.barycentric located.mixed earlier row
  rw [moved, movedAffine, original, show ((1 - clock) * first + clock * last) -
    ((1 - lower) * first + lower * last) = (clock - lower) * (last - first) by ring1, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_direct clockGap span (Arithmetic.abs_nonneg_direct _)
    ((Arithmetic.abs_nonneg_direct _).trans clockGap)

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.FiberLocation
