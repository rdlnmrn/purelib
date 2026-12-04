module

public import Purelib.Geometry.Space.Box.Tetrahedra.Planes
public import Purelib.Geometry.Space.Tetrahedron.Fiber.FaceCoordinates
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Affine cuts at fixed normalized coordinates of an original fiber face -/

namespace Purelib.Geometry.Space.Box

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Space.Tetrahedron (Barycentric Fiber)

/-- The linear coefficient of an original vertex in the selected normalized-coordinate inequality. -/
private def fiberPlaneValue (labels : Fin 4 → Bool) (side : Bool) (slot : Fin 4)
    (threshold : Rational) (vertex : Fin 4) : Rational :=
  (if vertex = slot then 1 else 0) - (if labels vertex = side then threshold else 0)

/-- Cut the original tetrahedron at one rational coordinate of its selected normalized face.

The signed ambient plane is the selected original weight minus the
threshold times the original total mass on that side. In a two-by-two
section, choosing one original vertex from each side permits both
families of rectangular chart cuts.
-/
public def tetrahedronFiberPlane (box : Box) (index : Fin 6) (labels : Fin 4 → Bool) (side : Bool)
    (slot : Fin 4) (threshold : Rational) : Plane3 Rational :=
  box.tetrahedronAffinePlane index (fiberPlaneValue labels side slot threshold)

/-- The ambient plane reads the original barycentric inequality at every point of the tetrahedron. -/
public theorem tetrahedronFiberPlane_read (box : Box) (proper : box.Proper) (index : Fin 6)
    (labels : Fin 4 → Bool) (side : Bool) (slot : Fin 4) (threshold : Rational) (point : Barycentric) :
    let plane := box.tetrahedronFiberPlane index labels side slot threshold
    plane.normal.dot (point.position (box.tetrahedronVertices index)) + plane.constant =
      point.weight slot - threshold * point.mass labels side := by
  let coefficients := fiberPlaneValue labels side slot threshold
  let position := fun axis => point.affine (box.tetrahedronCoordinate index axis)
  let located : box.TetrahedronLocation position := ⟨index, point, box.tetrahedron_position_eq index point⟩
  have read (vertex : Fin 4) : box.tetrahedronWeights index position vertex = point.weight vertex :=
    box.tetrahedronWeights_of_location proper located vertex
  rw [box.tetrahedron_position_eq index point]
  have level := box.tetrahedronAffinePlane_level index coefficients position
  change (box.tetrahedronFiberPlane index labels side slot threshold).normal.dot
    ⟨position 0, position 1, position 2⟩ + (box.tetrahedronFiberPlane index labels side slot threshold).constant = _
  rw [show box.tetrahedronFiberPlane index labels side slot threshold =
    box.tetrahedronAffinePlane index coefficients from rfl, level]
  calc
    _ = sumFin (fun vertex => (if vertex = slot then point.weight vertex else 0) -
        threshold * point.part labels side vertex) := by
      apply sumFin_congr
      intro vertex
      rw [read vertex]
      unfold coefficients fiberPlaneValue Barycentric.part
      by_cases selected : vertex = slot <;> by_cases member : labels vertex = side
      · rw [ite_eq_left selected, ite_eq_left selected, ite_eq_left member, ite_eq_left member]
        ring1
      · rw [ite_eq_left selected, ite_eq_left selected, ite_eq_right member, ite_eq_right member]
        ring1
      · rw [ite_eq_right selected, ite_eq_right selected, ite_eq_left member, ite_eq_left member]
        ring1
      · rw [ite_eq_right selected, ite_eq_right selected, ite_eq_right member, ite_eq_right member]
        ring1
    _ = _ := by rw [sumFin_sub, sumFin_ite_eq, sumFin_mul_left]; rfl

/-- The same ambient cut tests an original fiber coordinate at every interior crossing on that fiber. -/
public theorem tetrahedronFiberPlane_nonneg_iff (box : Box) (proper : box.Proper) (index : Fin 6)
    {labels : Fin 4 → Bool} (fiber : Fiber labels) (side : Bool) (slot : Fin 4) (belongs : labels slot = side)
    (threshold : Rational) {time : Rational} (positive : 0 < time) (below : time < 1) :
    let plane := box.tetrahedronFiberPlane index labels side slot threshold
    0 ≤ plane.normal.dot ((fiber.atTime time positive.le below.le).position (box.tetrahedronVertices index)) +
      plane.constant ↔ threshold ≤ (fiber.endpoint side).weight slot := by
  dsimp only
  rw [box.tetrahedronFiberPlane_read proper index labels side slot threshold]
  exact fiber.faceLevel_nonneg_iff positive below side slot belongs threshold

/-- Changing the interior root clock scales the same cut level by a strictly positive factor.

The ratio uses the two actual masses on the selected original face.
It preserves both weak halfspaces and the exact boundary of this cut.
-/
public theorem tetrahedronFiberPlane_levelScale (box : Box) (proper : box.Proper) (index : Fin 6)
    {labels : Fin 4 → Bool} (fiber : Fiber labels) (side : Bool) (slot : Fin 4) (belongs : labels slot = side)
    (threshold : Rational) {first last : Rational} (firstPositive : 0 < first) (firstBelow : first < 1)
    (lastPositive : 0 < last) (lastBelow : last < 1) :
    let plane := box.tetrahedronFiberPlane index labels side slot threshold
    let read := fun point : Barycentric => plane.normal.dot (point.position (box.tetrahedronVertices index)) +
      plane.constant
    ∃ scale : Rational, 0 < scale ∧
      read (fiber.atTime last lastPositive.le lastBelow.le) =
        scale * read (fiber.atTime first firstPositive.le firstBelow.le) := by
  let before := if side then first else 1 - first
  let after := if side then last else 1 - last
  have firstMass : 0 < before := by
    cases side
    · exact Arithmetic.sub_pos_direct firstBelow
    · exact firstPositive
  have lastMass : 0 < after := by
    cases side
    · exact Arithmetic.sub_pos_direct lastBelow
    · exact lastPositive
  let scale := after / before
  have mass := Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne after before firstMass.ne'
  dsimp only
  refine ⟨scale, Field.div_pos_direct lastMass firstMass, ?_⟩
  rw [box.tetrahedronFiberPlane_read proper index labels side slot threshold,
    box.tetrahedronFiberPlane_read proper index labels side slot threshold,
    fiber.faceLevel_atTime first firstPositive.le firstBelow.le side slot belongs threshold,
    fiber.faceLevel_atTime last lastPositive.le lastBelow.le side slot belongs threshold]
  let offset := (fiber.endpoint side).weight slot - threshold
  change after * offset = scale * (before * offset)
  calc
    _ = (scale * before) * offset := congrArg (fun value => value * offset) mass.symm
    _ = _ := by ring1

end Purelib.Geometry.Space.Box
