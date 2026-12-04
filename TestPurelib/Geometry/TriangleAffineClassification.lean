module

import Purelib.Geometry.Triangles.AffineCut

/-! Ordinary-import computation of the actual finite affine classifier. -/

namespace TestPurelib.Geometry.TriangleAffineClassification

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Triangles.AffineCut
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The first oriented side of the unit square. -/
private def first : Canonical := ⟨0, 0⟩

/-- The end of the first oriented side of the unit square. -/
private def last : Canonical := ⟨1, 0⟩

/-- The original triangle containing the unit square. -/
private def triangle : CoordinateTriangle := ⟨⟨-1, -1⟩, ⟨5, -1⟩, ⟨-1, 5⟩⟩

/-- The first original occurrence has level negative one. -/
private theorem firstLevel : level first last triangle.first = -1 := by
  rw [level_eq]
  decide +kernel

/-- The second original occurrence has level negative one. -/
private theorem secondLevel : level first last triangle.second = -1 := by
  rw [level_eq]
  decide +kernel

/-- The third original occurrence has level five. -/
private theorem thirdLevel : level first last triangle.third = 5 := by
  rw [level_eq]
  decide +kernel

/-- Both side readings retain the same original first occurrence. -/
example : reading true first last triangle.first = -1 := by
  rw [reading_true, firstLevel]

example : reading false first last triangle.first = 1 := by
  rw [reading_false, firstLevel]
  decide +kernel

/-- The crossing fraction is read from the original scalar readings. -/
example : fraction 5 (-1) = (5 / 6 : Rational) := by
  rw [fraction_eq]
  decide +kernel

/-- The original crossing selects its actual third cyclic occurrence on the positive side. -/
example : ∃ apex : Apex first last triangle,
    classify first last triangle = .inr (.inr apex) ∧ apex.1 = 2 ∧ apex.2.val = true := by
  apply classify_crossing_third
  · change ¬ (level first last triangle.first = 0 ∧ _)
    rw [firstLevel]
    decide +kernel
  · rw [firstLevel, secondLevel, thirdLevel]
    decide +kernel
  · rw [firstLevel, secondLevel, thirdLevel]
    decide +kernel
  · rw [firstLevel]
    decide +kernel
  · rw [secondLevel]
    decide +kernel

end TestPurelib.Geometry.TriangleAffineClassification
