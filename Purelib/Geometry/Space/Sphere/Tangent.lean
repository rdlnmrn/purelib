module

public import Purelib.LinearAlgebra.Coordinates3.Vector.Rational
import Purelib.Tactic.Ring

/-!
# Tangent projection at original rational unit vectors

The original ambient unit vector remains the normal owner. Projection
removes its actual radial component using only finite rational coordinate
operations, with no normalized replacement vector or square root.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Tangent

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- A vector is tangent at the same original sphere normal when their actual dot product vanishes. -/
@[expose] def Contains (point vector : Vector3 Rational) : Prop := Vector3.dot point vector = 0

/-- Remove the original normal's dot-product component from the supplied ambient vector. -/
@[expose] def project (point vector : Vector3 Rational) : Vector3 Rational :=
  Vector3.sub vector (Vector3.scale (Vector3.dot point vector) point)

/-- Projection at an actual unit normal produces a vector tangent at that same original point. -/
theorem project_contains (point vector : Vector3 Rational) (unit : point.quadrance = 1) :
    Contains point (project point vector) := by
  change point.t * point.t + point.r * point.r + point.s * point.s = 1 at unit
  unfold Contains project Vector3.sub Vector3.scale Vector3.dot
  calc
    _ = (point.t * vector.t + point.r * vector.r + point.s * vector.s) *
        (1 - (point.t * point.t + point.r * point.r + point.s * point.s)) := by ring1
    _ = 0 := by rewrite [unit]; ring1

/-- Projection retains a supplied original tangent vector exactly. -/
theorem project_of_contains (point vector : Vector3 Rational) (tangent : Contains point vector) :
    project point vector = vector := by
  change Vector3.dot point vector = 0 at tangent
  unfold project
  rewrite [tangent]
  apply Vector3.ext <;> dsimp only [Vector3.sub, Vector3.scale] <;> ring1

/-- The actual radial multiple of the same original unit normal has zero tangential projection. -/
theorem project_scale_normal (point : Vector3 Rational) (unit : point.quadrance = 1) (factor : Rational) :
    project point (Vector3.scale factor point) = Vector3.zero := by
  change point.t * point.t + point.r * point.r + point.s * point.s = 1 at unit
  have pairing : Vector3.dot point (Vector3.scale factor point) = factor := by
    unfold Vector3.dot Vector3.scale
    calc
      _ = factor * (point.t * point.t + point.r * point.r + point.s * point.s) := by ring1
      _ = factor := by rewrite [unit]; ring1
  unfold project
  rewrite [pairing]
  apply Vector3.ext <;> dsimp only [Vector3.sub, Vector3.scale, Vector3.zero] <;> ring1

/-- Projection preserves the same two supplied ambient vectors' rational linear combination. -/
theorem project_linear (point first second : Vector3 Rational) (left right : Rational) :
    project point (Vector3.add (Vector3.scale left first) (Vector3.scale right second)) =
      Vector3.add (Vector3.scale left (project point first)) (Vector3.scale right (project point second)) := by
  apply Vector3.ext <;> dsimp only [project, Vector3.sub, Vector3.add, Vector3.scale, Vector3.dot] <;> ring1

end Purelib.Geometry.Space.Sphere.Tangent
