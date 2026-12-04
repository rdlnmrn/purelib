module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Coordinates
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Edge
import Purelib.Data.Rat.Fraction.Field
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Tactic.Ring

/-! # Original triangle facet planes along a retained direction -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The value of an affine plane is the same normalized weighted sum of its original corner values. -/
public theorem level_trianglePosition (plane : Plane3 Rational) (corners : Fin 3 → Vector3 Rational)
    (weights : Fin 3 → Rational) (total : sumFin weights = 1) :
    level plane (trianglePosition corners weights) =
      sumFin (fun slot => weights slot * level plane (corners slot)) := by
  let t := fun slot => weights slot * (corners slot).t
  let r := fun slot => weights slot * (corners slot).r
  let s := fun slot => weights slot * (corners slot).s
  change plane.normal.t * sumFin t + plane.normal.r * sumFin r + plane.normal.s * sumFin s + plane.constant = _
  calc
    _ = sumFin (fun slot => plane.normal.t * t slot + plane.normal.r * r slot + plane.normal.s * s slot +
        weights slot * plane.constant) := by
      rw [sumFin_add, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left,
        sumFin_mul_right, total, one_mul]
    _ = _ := by
      apply sumFin_congr
      intro slot
      dsimp only [t, r, s, level, Vector3.dot]
      ring1

/-- The original cyclic edge opposite the supplied corner. -/
private def facetEdge (corners : Fin 3 → Vector3 Rational) (facet : Fin 3) : Vector3 Rational :=
  Vector3.displacement (corners (Corner.nextPosition facet)) (corners (Corner.previousPosition facet))

/-- The plane containing the original opposite edge in the supplied direction. -/
private def facetNormal (corners : Fin 3 → Vector3 Rational) (facet : Fin 3) (direction : Vector3 Rational) :
    Vector3 Rational := direction.cross (facetEdge corners facet)

/-- The original signed determinant controls normalization of every cyclic facet plane. -/
private theorem facetNormal_test (corners : Fin 3 → Vector3 Rational) (facet : Fin 3) (direction : Vector3 Rational) :
    (facetNormal corners facet direction).dot
      (Vector3.displacement (corners (Corner.nextPosition facet)) (corners facet)) =
    Vector3.determinant (triangleEdge corners 1) (triangleEdge corners 2) direction := by
  have slots : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
  rcases slots facet with rfl | rfl | rfl <;>
    unfold facetNormal facetEdge triangleEdge Vector3.cross Vector3.dot Vector3.displacement Vector3.determinant
  · rw [show Corner.nextPosition 0 = 1 from rfl, show Corner.previousPosition 0 = 2 from rfl]
    ring1
  · rw [show Corner.nextPosition 1 = 2 from rfl, show Corner.previousPosition 1 = 0 from rfl]
    ring1
  · rw [show Corner.nextPosition 2 = 0 from rfl, show Corner.previousPosition 2 = 1 from rfl]
    ring1

/-- The opposite-edge plane normalized to value one at the remaining original corner.

Its oriented normal is perpendicular to the original edge and the
same ambient direction. The triangle determinant is its exact scale.
-/
public def facetPlane (corners : Fin 3 → Vector3 Rational) (facet : Fin 3)
    (direction : Vector3 Rational) : Plane3 Rational :=
  let determinant := Vector3.determinant (triangleEdge corners 1) (triangleEdge corners 2) direction
  let normal := (facetNormal corners facet direction).scale determinant⁻¹
  ⟨normal, -(normal.dot (corners (Corner.nextPosition facet)))⟩

/-- The normalized facet plane level is unchanged along the same ambient direction. -/
public theorem facetPlane_slide (corners : Fin 3 → Vector3 Rational) (facet : Fin 3)
    (direction point : Vector3 Rational) (step : Rational) :
    level (facetPlane corners facet direction) (point.add (direction.scale step)) =
      level (facetPlane corners facet direction) point := by
  let plane := facetPlane corners facet direction
  have orthogonal : plane.normal.dot direction = 0 := by
    change ((facetNormal corners facet direction).scale _).dot direction = 0
    rw [Vector3.dot_scale_left]
    unfold facetNormal
    rw [Vector3.cross_dot_left, mul_zero]
  change plane.normal.dot (point.add (direction.scale step)) + plane.constant = _
  rw [Vector3.dot_add_right, Vector3.dot_scale_right, orthogonal, mul_zero, add_zero]
  rfl

/-- Each original corner is read by its exact affine-coordinate selector on the normalized plane. -/
public theorem facetPlane_at_corner (corners : Fin 3 → Vector3 Rational) (facet : Fin 3) (direction : Vector3 Rational)
    (transverse : Vector3.determinant (triangleEdge corners 1) (triangleEdge corners 2) direction ≠ 0)
    (corner : Fin 3) :
    level (facetPlane corners facet direction) (corners corner) = if corner = facet then 1 else 0 := by
  let determinant := Vector3.determinant (triangleEdge corners 1) (triangleEdge corners 2) direction
  let raw := facetNormal corners facet direction
  have reading (slot : Fin 3) : level (facetPlane corners facet direction) (corners slot) =
      determinant⁻¹ * raw.dot (Vector3.displacement (corners (Corner.nextPosition facet)) (corners slot)) := by
    change (raw.scale determinant⁻¹).dot (corners slot) +
        -((raw.scale determinant⁻¹).dot (corners (Corner.nextPosition facet))) = _
    rw [Vector3.dot_scale_left, Vector3.dot_scale_left]
    unfold Vector3.dot Vector3.displacement
    ring1
  rw [reading]
  have slots : ∀ i j : Fin 3, j = i ∨ j = Corner.nextPosition i ∨ j = Corner.previousPosition i := by decide +kernel
  have distinct : ∀ i : Fin 3, Corner.nextPosition i ≠ i ∧ Corner.previousPosition i ≠ i := by decide +kernel
  rcases slots facet corner with same | same | same
  · rw [same, ite_eq_left rfl]
    change determinant⁻¹ * (facetNormal corners facet direction).dot _ = 1
    rw [facetNormal_test]
    exact Purelib.Data.Rat.Fraction.Field.inv_mul_cancel determinant transverse
  · rw [same, ite_eq_right (distinct facet).1]
    unfold Vector3.displacement Vector3.dot
    ring1
  · rw [same, ite_eq_right (distinct facet).2]
    change determinant⁻¹ * (direction.cross (facetEdge corners facet)).dot (facetEdge corners facet) = 0
    rw [Vector3.cross_dot_right, mul_zero]

/-- The normalized plane reads the selected signed barycentric coordinate at every affine point of the face. -/
public theorem facetPlane_weight (corners : Fin 3 → Vector3 Rational) (facet : Fin 3) (direction : Vector3 Rational)
    (transverse : Vector3.determinant (triangleEdge corners 1) (triangleEdge corners 2) direction ≠ 0)
    {point : Vector3 Rational} (row : AffineCoordinates corners point) :
    level (facetPlane corners facet direction) point = row.val.val facet := by
  calc
    _ = level (facetPlane corners facet direction) (trianglePosition corners row.val.val) :=
      congrArg (level (facetPlane corners facet direction)) row.property.symm
    _ = _ := ?_
  rw [level_trianglePosition _ _ _ row.val.property]
  refine (sumFin_congr (fun slot => ?_)).trans (sumFin_ite_eq facet row.val.val)
  rw [facetPlane_at_corner corners facet direction transverse]
  by_cases selected : slot = facet
  · rw [ite_eq_left selected, ite_eq_left selected, mul_one]
  · rw [ite_eq_right selected, ite_eq_right selected, mul_zero]

end Purelib.Geometry.Surfaces.Triangulation.AffineCut
