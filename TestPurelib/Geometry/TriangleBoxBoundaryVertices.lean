module

-- The experiment reduces the original four-stage sequence and its stored leaves.
import Purelib.Geometry.Triangles.BoxRefinement
-- The sequence reduces the original affine classifier and crossing cache.
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

namespace TestPurelib.Geometry.TriangleBoxBoundaryVertices

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A triangle strictly containing the unit box. -/
private def triangle : CoordinateTriangle := ⟨⟨-1, -1⟩, ⟨5, -1⟩, ⟨-1, 5⟩⟩

/-- The original four ordered cuts. -/
private def work := boxLineSequence Box.unit triangle

/-- Select the sixth retained face occurrence. -/
private def selected : Fin work.leaves.length := ⟨5, by decide +kernel⟩

/-- Its first vertex is on the interior of the left box side. -/
example : (work.leaves[selected.val]'selected.isLt).first = (⟨0, 3 / 4⟩ : Canonical) := by
  decide +kernel

/-- Every closed-square point has strictly positive original barycentric coordinates. -/
private def inside (z : Canonical) (bounds : Box.unit.Contains z) :
    {value : InteriorPoint (point triangle.first) (point triangle.second) (point triangle.third) //
      value.point = point z} := by
  have b : (0 : Rational) ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ 1 := bounds
  have p₁ : 0 < 4 - z.re - z.im := by
    have upper : z.re + z.im < 4 :=
      (Arithmetic.add_le_add_direct b.2.1 b.2.2.2).trans_lt (by decide)
    have positive := Arithmetic.sub_pos_direct upper
    have eq : 4 - (z.re + z.im) = 4 - z.re - z.im := by ring1
    exact eq ▸ positive
  have p₂ : 0 < z.re + 1 := by
    have positive := Arithmetic.sub_pos_direct ((by decide : (-1 : Rational) < 0).trans_le b.1)
    have eq : z.re - (-1) = z.re + 1 := by ring1
    exact eq ▸ positive
  have p₃ : 0 < z.im + 1 := by
    have positive := Arithmetic.sub_pos_direct ((by decide : (-1 : Rational) < 0).trans_le b.2.2.1)
    have eq : z.im - (-1) = z.im + 1 := by ring1
    exact eq ▸ positive
  let first := (4 - z.re - z.im) / 6
  let second := (z.re + 1) / 6
  let third := (z.im + 1) / 6
  have normalized : first + second + third = 1 := by
    dsimp [first, second, third]
    simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = (6 : Rational)⁻¹ * 6 := by ring1
      _ = 1 := by decide
  let value := InteriorPoint.ofWeights (point triangle.first) (point triangle.second) (point triangle.third)
    first second third (Field.div_pos_direct p₁ (by decide)) (Field.div_pos_direct p₂ (by decide))
    (Field.div_pos_direct p₃ (by decide)) normalized
  refine ⟨value, ?_⟩
  apply Point.ext <;>
    dsimp [value, InteriorPoint.ofWeights, point, triangle, Point.Affine.affineCombinationThree,
      first, second, third] <;>
    simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  · calc
      _ = z.re * ((6 : Rational)⁻¹ * 6) := by ring1
      _ = z.re := by rw [show (6 : Rational)⁻¹ * 6 = 1 by decide]; ring1
  · calc
      _ = z.im * ((6 : Rational)⁻¹ * 6) := by ring1
      _ = z.im := by rw [show (6 : Rational)⁻¹ * 6 = 1 by decide]; ring1

/-- The original triangle's edge lines miss every point of the closed square. -/
example (z : Canonical) (bounds : Box.unit.Contains z) :
    0 < Point.Determinant.positionDeterminant
      (Point.Vector.displacement (point triangle.first) (point triangle.second))
      (Point.Vector.displacement (point triangle.first) (point z)) ∧
    0 < Point.Determinant.positionDeterminant
      (Point.Vector.displacement (point triangle.second) (point triangle.third))
      (Point.Vector.displacement (point triangle.second) (point z)) ∧
    0 < Point.Determinant.positionDeterminant
      (Point.Vector.displacement (point triangle.third) (point triangle.first))
      (Point.Vector.displacement (point triangle.third) (point z)) := by
  have oriented := (inside z bounds).val.oriented (by decide)
  rw [(inside z bounds).property] at oriented
  exact oriented

/-- The witness lies strictly between the endpoints of the left box side. -/
example : (⟨0, 3 / 4⟩ : Canonical).re = 0 ∧
    0 < (⟨0, 3 / 4⟩ : Canonical).im ∧ (⟨0, 3 / 4⟩ : Canonical).im < 1 :=
  ⟨by decide, by decide, by decide⟩

/-- The original unit box has positive side lengths. -/
example : Box.unit.Proper := ⟨by decide, by decide⟩

end TestPurelib.Geometry.TriangleBoxBoundaryVertices
