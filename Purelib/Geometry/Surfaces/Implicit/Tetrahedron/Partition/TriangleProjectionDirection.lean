module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle.Projection
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Fixed-direction obstructions along a shared source point -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.Rat.Fraction (Rational mul_left_cancel_of_nonzero)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Location)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}

/-- The three actual scalar coordinates of the retained spatial direction. -/
public def rayVector (ray : Fin 3 → Rational) : Vector3 Rational := ⟨ray 0, ray 1, ray 2⟩

/-- Nonparallel lines through the same point can agree only with zero displacement. -/
public theorem pointOnLine_step_eq_zero_of_nonparallel {point first last : Fin 3 → Rational}
    (independent : (rayVector first).cross (rayVector last) ≠ ⟨0, 0, 0⟩)
    {firstStep lastStep : Rational}
    (same : ∀ axis, pointOnLine point first firstStep axis = pointOnLine point last lastStep axis) :
    firstStep = 0 := by
  let crossed := (rayVector first).cross (rayVector last)
  have displaced (axis : Fin 3) : firstStep * first axis = lastStep * last axis := by
    calc
      _ = pointOnLine point first firstStep axis - point axis := by unfold pointOnLine; ring1
      _ = pointOnLine point last lastStep axis - point axis := congrArg (fun value => value - point axis) (same axis)
      _ = _ := by unfold pointOnLine; ring1
  have shifts : (rayVector first).scale firstStep = (rayVector last).scale lastStep :=
    Vector3.ext (displaced 0) (displaced 1) (displaced 2)
  have scaled : crossed.scale firstStep = ⟨0, 0, 0⟩ := by
    change ((rayVector first).cross (rayVector last)).scale firstStep = _
    rw [← Vector3.cross_scale_left, shifts]
    apply Vector3.ext <;> unfold Vector3.cross Vector3.scale <;> dsimp only <;> ring1
  by_cases zero : firstStep = 0
  · exact zero
  · have each (axis : Vector3 Rational → Rational) (linear : axis (crossed.scale firstStep) = firstStep * axis crossed)
        (base : axis ⟨0, 0, 0⟩ = 0) : axis crossed = 0 :=
      mul_left_cancel_of_nonzero zero (linear.symm.trans
        ((congrArg axis scaled).trans (base.trans (mul_zero firstStep).symm)))
    exact False.elim (independent (Vector3.ext (each Vector3.t rfl rfl) (each Vector3.r rfl rfl)
      (each Vector3.s rfl rfl)))

set_option genInjectivity false in
/-- A shared source point with nonparallel original rays and a nonzero independent target residual. -/
public structure DirectionObstruction (volume : SectionVolume equation partition)
    (point first last : Fin 3 → Rational) where
  /-- The exact source point located in an original target tetrahedron. -/
  location : Location partition point
  /-- The retained exact sampled affinity at this unchanged source point. -/
  residual : Rational
  /-- The residual reads this original target location and its own samples. -/
  residual_eq : residual = volume.affineValue location
  /-- The shared source point is outside the target affine zero section. -/
  nonzero : residual ≠ 0
  /-- The original chosen ray directions have nonzero cross product. -/
  independent : (rayVector first).cross (rayVector last) ≠ ⟨0, 0, 0⟩

namespace DirectionObstruction

/-- Two actual zero projections along the two original rays cannot glue at this source point.

The target cells may differ. Exact affine agreement within the prepared
target makes the nonzero residual independent of which cell owns its
unchanged source point.
-/
public theorem noAgreement {volume : SectionVolume equation partition} {point first last : Fin 3 → Rational}
    (blocked : DirectionObstruction volume point first last) (faces : CheckedFaces partition) (proper : box.Proper)
    (firstStep lastStep : Rational)
    (projection : Location partition (pointOnLine point first firstStep))
    (zero : volume.affineValue projection = 0)
    (same : ∀ axis, pointOnLine point first firstStep axis = pointOnLine point last lastStep axis) : False := by
  have stepZero := pointOnLine_step_eq_zero_of_nonparallel blocked.independent same
  have sameSource (axis : Fin 3) : pointOnLine point first firstStep axis = point axis := by
    unfold pointOnLine
    rw [stepZero, zero_mul, add_zero]
  let original := projection.ofEqualCoordinates sameSource
  have originalZero : volume.affineValue original = 0 := zero
  exact blocked.nonzero (blocked.residual_eq.trans
    ((volume.affineValue_agrees faces proper blocked.location original).trans originalZero))

end DirectionObstruction
end Purelib.Geometry.Surfaces.Implicit.SectionVolume
