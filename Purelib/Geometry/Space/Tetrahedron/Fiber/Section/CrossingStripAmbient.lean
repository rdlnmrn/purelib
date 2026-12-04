module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.CrossingStrip
public import Purelib.Geometry.Space.Box.Tetrahedra.FiberPlanes

/-! # The two original contact-strip cuts as ambient tetrahedral planes -/

namespace Purelib.Geometry.Space.Tetrahedron.Quadrilateral.Trace.Crossing.Strip

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Space renaming Box → AmbientBox
open Metric (Plane3)

variable {left right : Trace} {extent : Bounds} {crossing : Crossing left right extent} {depth : Nat}

/-- The actual ambient cut uses the retained strip edge and the first original normalized coordinate. -/
public def ambientCut (strip : Strip crossing depth) (box : AmbientBox) (index : Fin 6)
    (upper : Bool) : Plane3 Rational :=
  box.tetrahedronFiberPlane index labels false 1 (strip.cut upper)

/-- The ambient cut level reads the same retained strip coordinate times the original negative-face mass. -/
public theorem ambientCut_level (strip : Strip crossing depth) (box : AmbientBox) (proper : box.Proper)
    (index : Fin 6) (upper : Bool) (fiber : Fiber labels) (time : Rational) (lower : 0 ≤ time) (higher : time ≤ 1) :
    let plane := strip.ambientCut box index upper
    plane.normal.dot ((fiber.atTime time lower higher).position (box.tetrahedronVertices index)) + plane.constant =
      (1 - time) * (fiber.first.weight 1 - strip.cut upper) := by
  let point := fiber.atTime time lower higher
  let threshold := strip.cut upper
  have level := box.tetrahedronFiberPlane_read proper index labels false 1 threshold point
  have scaled := fiber.faceLevel_atTime time lower higher false 1 (by decide +kernel) threshold
  dsimp only at scaled
  rw [fiber.endpoint_false, ite_eq_right (by decide +kernel : ¬ false = true)] at scaled
  exact level.trans scaled

/-- A chart port on the original seam lifts to that seam and to the very same physical strip cut.

The affine zero clock remains on its original fiber. The input
coordinate equality identifies the chosen strip edge regardless of
which of its two incident original arcs owns the port.
-/
public theorem ambientPort (strip : Strip crossing depth) (box : AmbientBox) (proper : box.Proper)
    (index : Fin 6) (upper : Bool) (fiber : Fiber labels) (values seam : Fin 4 → Rational)
    (negative : fiber.first.affine values < 0) (positive : 0 < fiber.last.affine values)
    (time : Rational) (lower : 0 ≤ time) (higher : time ≤ 1)
    (zero : (fiber.atTime time lower higher).affine values = 0)
    (alongCut : fiber.first.weight 1 = strip.cut upper)
    (onPort : (Trace.ofAffine values seam).level (fiber.first.weight 1) (fiber.last.weight 3) = 0) :
    let plane := strip.ambientCut box index upper
    let point := fiber.atTime time lower higher
    plane.normal.dot (point.position (box.tetrahedronVertices index)) + plane.constant = 0 ∧
      point.affine seam = 0 := by
  refine ⟨?_, (Trace.level_zero_iff fiber values seam negative positive time lower higher zero).mp onPort⟩
  have atCut := strip.ambientCut_level box proper index upper fiber time lower higher
  dsimp only at atCut
  rw [alongCut, sub_self, mul_zero] at atCut
  exact atCut

end Purelib.Geometry.Space.Tetrahedron.Quadrilateral.Trace.Crossing.Strip
