module

public import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Orientation of four rational spatial points

The determinant uses three displacements from an original reference
point. Its relation to an oriented triangle normal keeps the original
triangle and the original ray from the reference point.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The signed determinant of the three displacements from the same reference point. -/
@[expose] public def referenceDeterminant (reference first second third : Vector3 Rational) : Rational :=
  Vector3.determinant (Vector3.displacement reference first) (Vector3.displacement reference second)
    (Vector3.displacement reference third)

/-- The orientation determinant of the original ordered tetrahedral vertices. -/
@[expose] public def orientationDeterminant (vertices : Fin 4 → Vector3 Rational) : Rational :=
  referenceDeterminant (vertices 0) (vertices 1) (vertices 2) (vertices 3)

/-- Matching all original vertex positions preserves the orientation determinant. -/
public theorem orientationDeterminant_congr {first last : Fin 4 → Vector3 Rational}
    (same : ∀ index, first index = last index) : orientationDeterminant first = orientationDeterminant last := by
  unfold orientationDeterminant
  rw [same 0, same 1, same 2, same 3]

/-- Reversing the two final corners reverses the orientation at the same reference point. -/
public theorem referenceDeterminant_reverse (reference first second third : Vector3 Rational) :
    referenceDeterminant reference first third second = -referenceDeterminant reference first second third := by
  unfold referenceDeterminant Vector3.determinant
  ring1

/-- The determinant is the oriented triangle normal tested along the ray away from the reference point. -/
public theorem referenceDeterminant_normal (reference first second third : Vector3 Rational) :
    referenceDeterminant reference first second third =
      Vector3.dot (Vector3.cross (Vector3.displacement first second) (Vector3.displacement first third))
        (Vector3.displacement reference first) := by
  unfold referenceDeterminant Vector3.determinant Vector3.cross Vector3.dot Vector3.displacement
  ring1

/-- Read the original directed edge at its affine parameter. -/
@[expose] public def edgePoint (first last : Vector3 Rational) (time : Rational) : Vector3 Rational :=
  Vector3.add (Vector3.scale (1 - time) first) (Vector3.scale time last)

/-- A reversed edge uses the complementary clock of the same spatial point. -/
public theorem edgePoint_reverse (first last : Vector3 Rational) (time : Rational) :
    edgePoint last first (1 - time) = edgePoint first last time := by
  apply Vector3.ext <;> unfold edgePoint Vector3.add Vector3.scale <;> ring1

end Purelib.Geometry.Space.Tetrahedron
