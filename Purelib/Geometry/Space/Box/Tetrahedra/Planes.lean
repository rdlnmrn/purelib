module

public import Purelib.Geometry.Space.Box.Tetrahedra
public import Purelib.Geometry.Space.Metric
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # The exact oriented facet planes of a box tetrahedron

The four plane values are the four original signed barycentric weights.
The normal of each plane comes from the existing staircase edges of
that tetrahedron, with each change divided by its original box width.
-/

namespace Purelib.Geometry.Space.Box

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The scalar readings selecting precisely one original tetrahedron vertex. -/
private def vertexIndicator (slot vertex : Fin 4) : Rational :=
  if vertex = slot then 1 else 0

/-- The change in an original signed weight along an ambient axis of the box. -/
private def weightSlope (box : Box) (index : Fin 6) (slot : Fin 4) (axis : Fin 3) : Rational :=
  let edge := tetrahedronAxisEdge index axis
  (vertexIndicator slot edge.2 - vertexIndicator slot edge.1) / (box.axis axis).width

/-- Select the exact original weight from a finite tetrahedron affine reading. -/
private theorem weightedIndicator (weights : Fin 4 → Rational) (slot : Fin 4) :
    sumFin (fun vertex => weights vertex * vertexIndicator slot vertex) = weights slot := by
  refine (sumFin_congr (fun vertex => ?_)).trans (sumFin_ite_eq slot weights)
  unfold vertexIndicator
  by_cases selected : vertex = slot
  · rw [ite_eq_left selected, ite_eq_left selected, mul_one]
  · rw [ite_eq_right selected, ite_eq_right selected, mul_zero]

/-- Changing only one ambient axis changes the actual signed weight by its corresponding slope. -/
private theorem weight_axis_gap (box : Box) (index : Fin 6) (slot : Fin 4) (axis : Fin 3)
    (first last : Fin 3 → Rational) (same : ∀ other, other ≠ axis → first other = last other) :
    box.tetrahedronWeights index last slot - box.tetrahedronWeights index first slot =
      (last axis - first axis) * weightSlope box index slot axis := by
  have tested := box.tetrahedronAffine_axis_gap index axis first last same (vertexIndicator slot)
  dsimp only at tested
  rw [weightedIndicator, weightedIndicator] at tested
  refine tested.trans ?_
  unfold weightSlope
  rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
  ring1

/-- The original tetrahedron facet opposite the supplied vertex, oriented into the tetrahedron.

The original index pairs enumerate all four facet planes of each of the
six tetrahedra. The plane value retains the scale of its signed weight.
-/
public def tetrahedronWeightPlane (box : Box) (index : Fin 6) (slot : Fin 4) : Plane3 Rational :=
  let slope := weightSlope box index slot
  ⟨⟨slope 0, slope 1, slope 2⟩, box.tetrahedronWeights index (fun _ => 0) slot⟩

/-- The exact plane value is the original signed barycentric weight at any rational point. -/
public theorem tetrahedronWeightPlane_read (box : Box) (index : Fin 6) (slot : Fin 4)
    (point : Fin 3 → Rational) :
    let plane := box.tetrahedronWeightPlane index slot
    plane.normal.dot ⟨point 0, point 1, point 2⟩ + plane.constant =
      box.tetrahedronWeights index point slot := by
  let origin : Fin 3 → Rational := fun _ => 0
  let first : Fin 3 → Rational := fun axis => if axis = 0 then point 0 else 0
  let second : Fin 3 → Rational := fun axis => if axis = 2 then 0 else point axis
  have same₁ (axis : Fin 3) (different : axis ≠ 0) : origin axis = first axis := by
    change 0 = if axis = 0 then point 0 else 0
    rw [ite_eq_right different]
  have same₂ (axis : Fin 3) (different : axis ≠ 1) : first axis = second axis := by
    have casesAxis : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
    rcases casesAxis axis with same | same | same
    · cases same
      rfl
    · exact False.elim (different same)
    · cases same
      rfl
  have same₃ (axis : Fin 3) (different : axis ≠ 2) : second axis = point axis := by
    change (if axis = 2 then 0 else point axis) = point axis
    rw [ite_eq_right different]
  let weight := fun place => box.tetrahedronWeights index place slot
  let slope := weightSlope box index slot
  have x : weight first - weight origin = (point 0 - 0) * slope 0 :=
    weight_axis_gap box index slot 0 origin first same₁
  have y : weight second - weight first = (point 1 - 0) * slope 1 :=
    weight_axis_gap box index slot 1 first second same₂
  have z : weight point - weight second = (point 2 - 0) * slope 2 :=
    weight_axis_gap box index slot 2 second point same₃
  change slope 0 * point 0 + slope 1 * point 1 + slope 2 * point 2 + weight origin = weight point
  calc
    _ = (point 0 - 0) * slope 0 + (point 1 - 0) * slope 1 +
        (point 2 - 0) * slope 2 + weight origin := by ring1
    _ = _ := by rw [← x, ← y, ← z]; ring1


/-- The original signed barycentric weights preserve every finite affine combination.

The same original tetrahedron and vertex slot are used throughout. The
coefficients only need to sum to one, allowing both convex and signed
affine combinations.
-/
public theorem tetrahedronWeights_affine (box : Box) (index : Fin 6) (slot : Fin 4) {count : Nat}
    (points : Fin count → Fin 3 → Rational) (weights : Fin count → Rational) (total : sumFin weights = 1) :
    box.tetrahedronWeights index (fun axis => sumFin (fun i => weights i * points i axis)) slot =
      sumFin (fun i => weights i * box.tetrahedronWeights index (points i) slot) := by
  let plane := box.tetrahedronWeightPlane index slot
  let weighted := fun axis => sumFin (fun i => weights i * points i axis)
  let x := fun i => weights i * points i 0
  let y := fun i => weights i * points i 1
  let z := fun i => weights i * points i 2
  calc
    _ = plane.normal.dot ⟨weighted 0, weighted 1, weighted 2⟩ + plane.constant :=
      (box.tetrahedronWeightPlane_read index slot weighted).symm
    _ = sumFin (fun i => plane.normal.t * x i + (plane.normal.r * y i +
        (plane.normal.s * z i + weights i * plane.constant))) := by
      rw [sumFin_add, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left,
        sumFin_mul_right, total, one_mul]
      change plane.normal.t * sumFin x + plane.normal.r * sumFin y + plane.normal.s * sumFin z +
        plane.constant = _
      ring1
    _ = _ := by
      apply sumFin_congr
      intro i
      rw [← box.tetrahedronWeightPlane_read index slot (points i)]
      change _ = weights i * (plane.normal.t * points i 0 + plane.normal.r * points i 1 +
        plane.normal.s * points i 2 + plane.constant)
      dsimp only [x, y, z]
      ring1

/-- Combine the original signed weight planes with an arbitrary scalar reading at the four vertices. -/
public def tetrahedronAffinePlane (box : Box) (index : Fin 6) (values : Fin 4 → Rational) : Plane3 Rational :=
  let planes := box.tetrahedronWeightPlane index
  let coordinate := fun axis => sumFin (fun slot => values slot * axis (planes slot).normal)
  ⟨⟨coordinate Vector3.t, coordinate Vector3.r, coordinate Vector3.s⟩,
    sumFin (fun slot => values slot * (planes slot).constant)⟩

/-- The combined normal's directional reading is the same combination of original weight slopes. -/
public theorem tetrahedronAffinePlane_slope (box : Box) (index : Fin 6) (values : Fin 4 → Rational)
    (direction : Fin 3 → Rational) :
    (box.tetrahedronAffinePlane index values).normal.dot ⟨direction 0, direction 1, direction 2⟩ =
      sumFin (fun slot => (box.tetrahedronWeightPlane index slot).normal.dot
        ⟨direction 0, direction 1, direction 2⟩ * values slot) := by
  unfold tetrahedronAffinePlane Vector3.dot
  dsimp only
  rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_add, ← sumFin_add]
  exact sumFin_congr (fun slot => by ring1)

/-- The combined plane reads the original affine sum in the same signed coordinates. -/
public theorem tetrahedronAffinePlane_level (box : Box) (index : Fin 6) (values : Fin 4 → Rational)
    (point : Fin 3 → Rational) :
    let plane := box.tetrahedronAffinePlane index values
    plane.normal.dot ⟨point 0, point 1, point 2⟩ + plane.constant =
      sumFin (fun slot => box.tetrahedronWeights index point slot * values slot) := by
  have slope := box.tetrahedronAffinePlane_slope index values point
  dsimp only
  rw [slope]
  unfold tetrahedronAffinePlane
  dsimp only
  rw [← sumFin_add]
  apply sumFin_congr
  intro slot
  rw [← box.tetrahedronWeightPlane_read index slot point]
  ring1

end Purelib.Geometry.Space.Box
