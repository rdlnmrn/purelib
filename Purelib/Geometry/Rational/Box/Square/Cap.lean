module

public import Purelib.Geometry.Rational.Box.Square.Corners
import Purelib.Geometry.Rational.Box.Segment
public import Purelib.Topology.Mesh.IndexedQuadrilaterals
public import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Oriented two-triangle caps of rational squares

The four original corners determine two positively oriented parameter
triangles. Their retained opposite diagonal sews once, leaving precisely
the four original exterior sides in counterclockwise order.
-/

public section

namespace Purelib.Geometry.Rational.Box.Square

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing

/-- The original square corners in their positive cyclic order. -/
@[expose] def quadrilateral : IndexedQuadrilateral 4 := ⟨0, 1, 2, 3⟩

/-- The two original oriented parameter triangles separated by the same square diagonal. -/
@[expose] def face (index : Fin 2) : Stokes.OrientedTriangle 4 := quadrilateral.face index

/-- The signed determinant of an original square parameter face at its displayed half-width. -/
@[expose] def faceArea (radius : Fraction.Rational) (index : Fin 2) : Fraction.Rational :=
  let triangle := face index
  let first := corner radius triangle.first
  let second := corner radius triangle.second
  let third := corner radius triangle.third
  (second.re - first.re) * (third.im - first.im) - (third.re - first.re) * (second.im - first.im)

/-- Both ordered square faces have the same fourfold squared-radius determinant. -/
theorem faceArea_eq (radius : Fraction.Rational) (index : Fin 2) : faceArea radius index = 4 * radius ^ 2 := by
  by_cases first : index.val = 0
  · unfold faceArea face IndexedQuadrilateral.face
    rw [ite_eq_left first]
    change (radius - -radius) * (radius - -radius) - (radius - -radius) * (-radius - -radius) = 4 * radius ^ 2
    ring1
  · unfold faceArea face IndexedQuadrilateral.face
    rw [ite_eq_right first]
    change (radius - -radius) * (radius - -radius) - (-radius - -radius) * (radius - -radius) = 4 * radius ^ 2
    ring1

/-- Both original parameter triangles have positive orientation at every positive half-width. -/
theorem faceArea_positive {radius : Fraction.Rational} (positive : 0 < radius) (index : Fin 2) :
    0 < faceArea radius index :=
  (faceArea_eq radius index).symm ▸ Fraction.Order.Arithmetic.mul_pos_direct (by decide)
    (Fraction.Order.Arithmetic.pow_pos_direct positive 2)

/-- Sew the two original square faces along their same oppositely directed diagonal occurrences.

The retained sewing tree keeps both actual faces and its one selected seam.
Its exterior word has the original four bounded corners and positive order.
-/
@[expose] def cap : SewingTree.SewnPatch face :=
  SewingTree.SewnPatch.quadrilateral quadrilateral 0 1 rfl rfl

/-- The sewn square cap retains precisely the four original exterior sides. -/
theorem cap_boundary : cap.boundary = quadrilateral.boundary := rfl

/-- The original opposite diagonal pair supplies the sole retained square-cap seam. -/
theorem cap_seams : cap.seams = [quadrilateral.diagonal] := rfl

/-- The sewn square cap retains both original face occurrences in their original order. -/
theorem cap_faces : cap.faceIndices = [(0 : Fin 2), (1 : Fin 2)] := rfl

/-- Read one original exterior square side at its same bounded cyclic position. -/
@[expose] def edge (side : Fin 4) : Stokes.OrientedEdge 4 := quadrilateral.boundary[side.val]'side.isLt

/-- The original directed square side's exact affine point at a rational parameter. -/
@[expose] def edgePoint (radius : Fraction.Rational) (side : Fin 4) (time : Fraction.Rational) :
    Gaussian.Basic.Canonical :=
  Affine.line (corner radius (edge side).start)
    (corner radius (edge side).finish - corner radius (edge side).start) time

/-- Every original square side starts at the retained same ordered corner. -/
theorem edgePoint_zero (radius : Fraction.Rational) (side : Fin 4) :
    edgePoint radius side 0 = corner radius (edge side).start := Affine.line_zero _ _

/-- Every original square side finishes at the retained same ordered corner. -/
theorem edgePoint_one (radius : Fraction.Rational) (side : Fin 4) :
    edgePoint radius side 1 = corner radius (edge side).finish := Affine.line_one _ _

/-- The whole original affine square side stays in its same closed parameter square. -/
theorem edgePoint_inside {radius : Fraction.Rational} (nonnegative : 0 ≤ radius) (side : Fin 4)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    (Box.symmetric radius nonnegative).Contains (edgePoint radius side time) :=
  Box.contains_line (corner_inside radius nonnegative (edge side).start)
    (corner_inside radius nonnegative (edge side).finish) inside

/-- Every unit parameter of each original directed side lies on the same actual square boundary.

Closed rectangle convexity supplies containment. The retained side's
unchanged real or imaginary coordinate identifies its original boundary
line, including both shared corners.
-/
theorem edgePoint_onBoundary {radius : Fraction.Rational} (nonnegative : 0 ≤ radius) (side : Fin 4)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    Box.Boundary.OnBoxBoundary (Box.symmetric radius nonnegative) (edgePoint radius side time) := by
  refine ⟨edgePoint_inside nonnegative side inside, ?_⟩
  by_cases zero : side.val = 0
  · have same : side = 0 := Fin.ext zero
    subst side
    exact Or.inr (Or.inr (Or.inl (Affine.Segment.line_im_of_eq (corner radius 0) (corner radius 1) rfl time)))
  by_cases one : side.val = 1
  · have same : side = 1 := Fin.ext one
    subst side
    exact Or.inr (Or.inl (Affine.Segment.line_re_of_eq (corner radius 1) (corner radius 2) rfl time))
  by_cases two : side.val = 2
  · have same : side = 2 := Fin.ext two
    subst side
    exact Or.inr (Or.inr (Or.inr (Affine.Segment.line_im_of_eq (corner radius 2) (corner radius 3) rfl time)))
  have same : side = 3 := Fin.ext (by have bounded := side.isLt; omega0)
  subst side
  exact Or.inl (Affine.Segment.line_re_of_eq (corner radius 3) (corner radius 0) rfl time)

end Purelib.Geometry.Rational.Box.Square
