module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Tangent
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement
import Purelib.Tactic.Ring

/-! # The normalized face coordinates along an original tetrahedral fiber -/

namespace Purelib.Geometry.Space.Tetrahedron.Fiber

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {labels : Fin 4 → Bool}

/-- A normalized coordinate test has an affine level on the original tetrahedron.

The test scales by the original selected-face mass along the fiber.
The vertex tested must belong to that same original face.
-/
public theorem faceLevel_atTime (fiber : Fiber labels) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (side : Bool) (slot : Fin 4) (belongs : labels slot = side)
    (threshold : Rational) :
    let point := fiber.atTime time lower upper
    point.weight slot - threshold * point.mass labels side =
      (if side then time else 1 - time) * ((fiber.endpoint side).weight slot - threshold) := by
  cases side
  · dsimp only
    rw [fiber.endpoint_false, fiber.atTime_weight, fiber.last_off slot belongs, fiber.atTime_mass_first,
      ite_eq_right (by decide +kernel : ¬ false = true)]
    ring1
  · dsimp only
    rw [fiber.endpoint_true, fiber.atTime_weight, fiber.first_off slot belongs, fiber.atTime_mass,
      ite_eq_left (Eq.refl true)]
    ring1

/-- The affine inequality on an interior fiber point is exactly its normalized face-coordinate inequality. -/
public theorem faceLevel_nonneg_iff (fiber : Fiber labels) {time : Rational}
    (positive : 0 < time) (below : time < 1) (side : Bool) (slot : Fin 4) (belongs : labels slot = side)
    (threshold : Rational) :
    let point := fiber.atTime time positive.le below.le
    0 ≤ point.weight slot - threshold * point.mass labels side ↔ threshold ≤ (fiber.endpoint side).weight slot := by
  dsimp only
  rw [fiber.faceLevel_atTime time positive.le below.le side slot belongs threshold]
  let mass := if side then time else 1 - time
  have nonzero : 0 < mass := by
    cases side
    · exact Arithmetic.sub_pos_direct below
    · exact positive
  constructor
  · intro level
    by_cases smaller : (fiber.endpoint side).weight slot < threshold
    · exact ((Arithmetic.mul_neg_of_pos_of_neg_direct nonzero (Arithmetic.sub_neg_direct smaller)).not_ge level).elim
    · exact Arithmetic.le_of_not_gt_direct smaller
  · intro inside
    exact Arithmetic.mul_nonneg_direct nonzero.le (Arithmetic.sub_nonneg_direct inside)

/-- An affine reading supported only on one original vertex reads that vertex. -/
private theorem affine_eq_of_singleton (point : Barycentric) (slot : Fin 4)
    (outside : ∀ other, other ≠ slot → point.weight other = 0) (values : Fin 4 → Rational) :
    point.affine values = values slot := by
  have only (other : Fin 4) : point.weight other = if other = slot then point.weight slot else 0 := by
    by_cases same : other = slot
    · cases same
      exact (ite_eq_left rfl).symm
    · exact (outside other same).trans (ite_eq_right same).symm
  have unit : point.weight slot = 1 :=
    (sumFin_ite_eq slot (fun _ => point.weight slot)).symm.trans ((sumFin_congr only).symm.trans point.total)
  change sumFin (fun other => point.weight other * values other) = _
  apply (sumFin_congr (fun other => ?_)).trans (sumFin_ite_eq slot values)
  rw [only other, unit]
  by_cases same : other = slot
  · rw [ite_eq_left same, ite_eq_left same, one_mul]
  · rw [ite_eq_right same, ite_eq_right same, zero_mul]

/-- If one complementary face has a unique vertex, its actual normalized endpoint is that vertex. -/
public theorem endpoint_position_singleton (fiber : Fiber labels) (side : Bool) (apex : Fin 4)
    (singleton : ∀ other, other ≠ apex → labels other ≠ side) (vertices : Fin 4 → Vector3 Rational) :
    (fiber.endpoint side).position vertices = vertices apex := by
  have outside (slot : Fin 4) (different : slot ≠ apex) : (fiber.endpoint side).weight slot = 0 := by
    have off := singleton slot different
    cases side
    · rw [fiber.endpoint_false]
      cases actual : labels slot
      · exact (off actual).elim
      · exact fiber.first_off slot actual
    · rw [fiber.endpoint_true]
      cases actual : labels slot
      · exact fiber.last_off slot actual
      · exact (off actual).elim
  apply Vector3.ext
  · exact affine_eq_of_singleton (fiber.endpoint side) apex outside (fun slot => (vertices slot).t)
  · exact affine_eq_of_singleton (fiber.endpoint side) apex outside (fun slot => (vertices slot).r)
  · exact affine_eq_of_singleton (fiber.endpoint side) apex outside (fun slot => (vertices slot).s)

/-- A fiber with one singleton side lies on the original ray through that vertex.

The other endpoint fixes the ray direction. The clock measured from the
apex is the original clock or its complement according to the side.
-/
public theorem atTime_position_from_apex (fiber : Fiber labels) (side : Bool) (apex : Fin 4)
    (singleton : ∀ other, other ≠ apex → labels other ≠ side) (vertices : Fin 4 → Vector3 Rational)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (fiber.atTime time lower upper).position vertices = (vertices apex).add
      ((Vector3.displacement (vertices apex) ((fiber.endpoint (!side)).position vertices)).scale
        (if side then 1 - time else time)) := by
  have center := fiber.endpoint_position_singleton side apex singleton vertices
  rw [fiber.atTime_position]
  cases side
  · rw [fiber.endpoint_false] at center
    rw [center]
    rw [show (!false) = true by decide +kernel, fiber.endpoint_true,
      ite_eq_right (by decide +kernel : ¬ false = true)]
    apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale, Vector3.displacement, Vector3.sub] <;> ring1
  · rw [fiber.endpoint_true] at center
    rw [center]
    rw [show (!true) = false by decide +kernel, fiber.endpoint_false, ite_eq_left (Eq.refl true)]
    apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.scale, Vector3.displacement, Vector3.sub] <;> ring1

end Purelib.Geometry.Space.Tetrahedron.Fiber
