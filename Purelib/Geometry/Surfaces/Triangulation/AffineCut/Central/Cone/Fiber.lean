module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central.Clip
public import Purelib.Geometry.Space.Tetrahedron.Fiber.FaceCoordinates
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact local cone clipping along a tetrahedral fiber with a singleton side -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Space.Tetrahedron (Fiber)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {labels : Fin 4 → Bool} {vertices : Fin 4 → Vector3 Rational} {apex : Fin 4}
  {side : Bool} {first last : Rational}

/-- The retained clock measured away from the singleton side is positive at interior positions. -/
private theorem apexClock_pos (side : Bool) {time : Rational} (positive : 0 < time) (below : time < 1) :
    0 < (if side then 1 - time else time) := by
  cases side
  · exact positive
  · exact Arithmetic.sub_pos_direct below

/-- An interior zero of a plane along one original singleton-side fiber is its exact central projection.

The apex and ray are the actual original vertex and complementary
endpoint. The prescribed zero and the original apex's nonzero plane
level force the same finite positive ray projection.
-/
public theorem centralPoint_eq_onFiber (plane : Plane3 Rational) (fiber : Fiber labels)
    (singleton : ∀ other, other ≠ apex → labels other ≠ side)
    (firstPositive : 0 < first) (firstBelow : first < 1) (lastPositive : 0 < last) (lastBelow : last < 1)
    (apexLevel : level plane (vertices apex) ≠ 0)
    (zero : level plane ((fiber.atTime last lastPositive.le lastBelow.le).position vertices) = 0) :
    centralPoint plane (vertices apex) ((fiber.atTime first firstPositive.le firstBelow.le).position vertices) =
      (fiber.atTime last lastPositive.le lastBelow.le).position vertices := by
  let center := vertices apex
  let far := (fiber.endpoint (!side)).position vertices
  let start := (fiber.atTime first firstPositive.le firstBelow.le).position vertices
  let finish := (fiber.atTime last lastPositive.le lastBelow.le).position vertices
  let firstClock := if side then 1 - first else first
  let lastClock := if side then 1 - last else last
  let ray := Vector3.displacement center far
  let slope := centralSlope plane center far
  have startRay : start = center.add (ray.scale firstClock) :=
    fiber.atTime_position_from_apex side apex singleton vertices first firstPositive.le firstBelow.le
  have finishRay : finish = center.add (ray.scale lastClock) :=
    fiber.atTime_position_from_apex side apex singleton vertices last lastPositive.le lastBelow.le
  have displacement : Vector3.displacement center start = ray.scale firstClock := by
    rw [startRay]
    apply Vector3.ext <;> dsimp only [Vector3.displacement, Vector3.add, Vector3.sub] <;> ring1
  have firstSlope : centralSlope plane center start = firstClock * slope := by
    change plane.normal.dot (Vector3.displacement center start) = firstClock * plane.normal.dot ray
    rw [displacement, Vector3.dot_scale_right]
  have lastLevel : level plane center + lastClock * slope = 0 :=
    (level_onRay plane center far lastClock).symm.trans ((congrArg (level plane) finishRay).symm.trans zero)
  have lastScaled : lastClock * slope = -level plane center := by
    calc
      _ = (level plane center + lastClock * slope) - level plane center := by ring1
      _ = _ := by rw [lastLevel]; ring1
  have nonzero : slope ≠ 0 := by
    intro stops
    rw [stops, mul_zero, add_zero] at lastLevel
    exact apexLevel lastLevel
  have startNonzero : centralSlope plane center start ≠ 0 :=
    firstSlope.symm ▸ Fraction.Field.mul_ne_zero_direct (apexClock_pos side firstPositive firstBelow).ne' nonzero
  have projected : centralStep plane center start * firstClock = lastClock := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := slope) nonzero
    calc
      _ = centralStep plane center start * centralSlope plane center start := by rw [firstSlope]; ring1
      _ = -level plane center := centralStep_mul_slope plane center start startNonzero
      _ = _ := lastScaled.symm
  change centralPoint plane center start = finish
  rw [centralPoint, displacement, finishRay, Vector3.scale_scale, projected]

namespace Cone

variable {target source : Fin 3 → Vector3 Rational} {cone : Cone (vertices apex) target}

/-- Exact original cone membership is the same at all interior crossings of one singleton-side fiber. -/
public theorem contains_iff_onFiber (cone : Cone (vertices apex) target) (fiber : Fiber labels)
    (singleton : ∀ other, other ≠ apex → labels other ≠ side)
    (firstPositive : 0 < first) (firstBelow : first < 1) (lastPositive : 0 < last) (lastBelow : last < 1) :
    cone.Contains ((fiber.atTime first firstPositive.le firstBelow.le).position vertices) ↔
      cone.Contains ((fiber.atTime last lastPositive.le lastBelow.le).position vertices) := by
  rw [fiber.atTime_position_from_apex side apex singleton vertices first firstPositive.le firstBelow.le,
    fiber.atTime_position_from_apex side apex singleton vertices last lastPositive.le lastBelow.le]
  let far := (fiber.endpoint (!side)).position vertices
  exact (cone.contains_scale_iff far _ (apexClock_pos side firstPositive firstBelow)).trans
    (cone.contains_scale_iff far _ (apexClock_pos side lastPositive lastBelow)).symm

/-- The retained local clipped cells test the same original cone on either crossing of one fiber.

The source point uses the already checked affine chart weights. The
second point may come from a different sampled section on this fiber,
with the same original apex and complementary endpoint.
-/
public theorem clip_cover_onFiber (restricted : cone.Restrictions source) {chart : CoordinateTriangle}
    (constants : ∀ facet, (restricted.get facet).ConstantAdmitted)
    (cells : HalfspaceClip (clipLines restricted) chart)
    (fiber : Fiber labels) (singleton : ∀ other, other ≠ apex → labels other ≠ side)
    (firstPositive : 0 < first) (firstBelow : first < 1) (lastPositive : 0 < last) (lastBelow : last < 1)
    (weights : Fin 3 → Rational) (total : sumFin weights = 1)
    (original : trianglePosition source weights =
      (fiber.atTime first firstPositive.le firstBelow.le).position vertices) :
    (FaceContains chart (point ⟨weights 1, weights 2⟩) ∧
      cone.Contains ((fiber.atTime last lastPositive.le lastBelow.le).position vertices)) ↔
      ∃ child, (cells.cells.get child).Contains (point ⟨weights 1, weights 2⟩) := by
  have same := cone.contains_iff_onFiber fiber singleton firstPositive firstBelow lastPositive lastBelow
  refine Iff.trans ?_ (clip_cover restricted constants cells weights total)
  rw [original]
  exact ⟨fun included => ⟨included.1, same.mpr included.2⟩, fun included => ⟨included.1, same.mp included.2⟩⟩

end Cone
end Purelib.Geometry.Surfaces.Triangulation.AffineCut
