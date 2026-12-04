module

public import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Position-vector operations on plane coordinates

Displacements and the half-turn map retain the original endpoint coordinates.
Their readback identities are finite field algebra.
-/

public section

namespace Purelib.Geometry.Plane.Point.Vector

open Purelib.Algebra.Field (ExplicitField)
open Point.Determinant (positionDeterminant)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {K : Type*} [ExplicitField K]

/-- The position-vector displacement from the original source to its target. -/
@[expose] def displacement (source target : Point K) : Point K :=
  ⟨target.x - source.x, target.y - source.y⟩

/-- The rational half-turn map negates both original coordinates. -/
@[expose] def opposite (vector : Point K) : Point K :=
  ⟨-vector.x, -vector.y⟩

/-- Multiply both original position-vector coordinates by the same supplied scalar. -/
@[expose] def scale (factor : K) (vector : Point K) : Point K :=
  ⟨factor * vector.x, factor * vector.y⟩

/-- Scalar zero sends every original position vector to the original coordinate origin. -/
theorem scale_zero (vector : Point K) : scale 0 vector = ⟨0, 0⟩ := by
  apply Point.ext <;> dsimp only [scale] <;> ring1

/-- Scalar one preserves the same original position-vector coordinates. -/
theorem scale_one (vector : Point K) : scale 1 vector = vector := by
  apply Point.ext <;> dsimp only [scale] <;> ring1

/-- Successive scalar multiplications retain the original vector and multiply their supplied factors. -/
theorem scale_scale (first second : K) (vector : Point K) :
    scale first (scale second vector) = scale (first * second) vector := by
  apply Point.ext <;> dsimp only [scale] <;> ring1

/-- Reversing the original endpoints negates their displacement. -/
theorem displacement_reverse (source target : Point K) :
    displacement target source = opposite (displacement source target) := by
  apply Point.ext <;> unfold displacement opposite <;> ring1

/-- The half-turn map applied twice returns the original coordinates. -/
theorem opposite_opposite (vector : Point K) : opposite (opposite vector) = vector := by
  apply Point.ext <;> unfold opposite <;> ring1

/-- Translating the origin leaves the displacement between the two points unchanged. -/
theorem displacement_translate (source target shift : Point K) :
    displacement ⟨source.x + shift.x, source.y + shift.y⟩
      ⟨target.x + shift.x, target.y + shift.y⟩ = displacement source target := by
  apply Point.ext <;> unfold displacement <;> ring1

/-- A simultaneous half turn preserves the oriented determinant. -/
theorem determinant_opposite (first second : Point K) :
    positionDeterminant (opposite first) (opposite second) = positionDeterminant first second := by
  unfold opposite positionDeterminant
  ring1

end Purelib.Geometry.Plane.Point.Vector
