module

public import Purelib.Geometry.Rational.Box.Square.Collar
public import Purelib.Geometry.Rational.Box.Square.Corners
public import Purelib.Topology.Mesh.IndexedQuadrilaterals
public import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Oriented meshes between two concentric squares

The four outer and four inner corners determine four trapezoids, each
subdivided by its retained diagonal. Exact incidence cancellation retains
the outer counterclockwise cycle, the inner clockwise cycle and eight
internal seams. Filling the inner square with its original two triangles
cancels that inner cycle and leaves precisely the outer square.
-/

public section

namespace Purelib.Geometry.Rational.Box.Square.Collar

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals

/-- Embed each original inner corner in the annulus's same eight-vertex bank. -/
@[expose] def innerIndex (index : Fin 4) : Fin 8 := ⟨index.val, Nat.lt_trans index.isLt (by decide)⟩

/-- Embed each original outer corner after the four retained inner corners. -/
@[expose] def outerIndex (index : Fin 4) : Fin 8 := ⟨index.val + 4, by have bounded := index.isLt; omega0⟩

/-- The inner counterclockwise corners followed by the outer counterclockwise corners. -/
@[expose] def vertex (collar : Collar) (index : Fin 8) : Gaussian.Basic.Canonical :=
  if index.val = 0 then corner collar.radius 0
  else if index.val = 1 then corner collar.radius 1
  else if index.val = 2 then corner collar.radius 2
  else if index.val = 3 then corner collar.radius 3
  else if index.val = 4 then corner collar.outerRadius 0
  else if index.val = 5 then corner collar.outerRadius 1
  else if index.val = 6 then corner collar.outerRadius 2
  else corner collar.outerRadius 3

/-- Both original corner banks retain their exact readings under the displayed eight-vertex embeddings. -/
private theorem vertex_indices (collar : Collar) (index : Fin 4) :
    collar.vertex (innerIndex index) = corner collar.radius index ∧
      collar.vertex (outerIndex index) = corner collar.outerRadius index := by
  by_cases zero : index.val = 0
  · have same : index = 0 := Fin.ext zero
    subst index
    exact ⟨rfl, rfl⟩
  by_cases one : index.val = 1
  · have same : index = 1 := Fin.ext one
    subst index
    exact ⟨rfl, rfl⟩
  by_cases two : index.val = 2
  · have same : index = 2 := Fin.ext two
    subst index
    exact ⟨rfl, rfl⟩
  have same : index = 3 := Fin.ext (by have bounded := index.isLt; omega0)
  subst index
  exact ⟨rfl, rfl⟩

/-- Embedding an original inner corner preserves that exact Gaussian point. -/
theorem vertex_inner (collar : Collar) (index : Fin 4) :
    collar.vertex (innerIndex index) = corner collar.radius index := (vertex_indices collar index).1

/-- Embedding an original outer corner preserves that exact Gaussian point. -/
theorem vertex_outer (collar : Collar) (index : Fin 4) :
    collar.vertex (outerIndex index) = corner collar.outerRadius index := (vertex_indices collar index).2

/-- Every retained mesh vertex belongs to the same original outer square. -/
theorem vertex_inside (collar : Collar) (index : Fin 8) : collar.outerBox.Contains (collar.vertex index) := by
  have refines : collar.innerBox.Refines collar.outerBox :=
    ⟨Order.Arithmetic.neg_le_neg_direct collar.small.le, collar.small.le,
      Order.Arithmetic.neg_le_neg_direct collar.small.le, collar.small.le⟩
  unfold vertex
  split
  · exact refines.contains (corner_inside collar.radius collar.positive.le 0)
  · split
    · exact refines.contains (corner_inside collar.radius collar.positive.le 1)
    · split
      · exact refines.contains (corner_inside collar.radius collar.positive.le 2)
      · split
        · exact refines.contains (corner_inside collar.radius collar.positive.le 3)
        · split
          · exact corner_inside collar.outerRadius collar.outer_positive.le 0
          · split
            · exact corner_inside collar.outerRadius collar.outer_positive.le 1
            · split
              · exact corner_inside collar.outerRadius collar.outer_positive.le 2
              · exact corner_inside collar.outerRadius collar.outer_positive.le 3

/-- The bottom, right, top and left trapezoids in positive orientation. -/
@[expose] def quadrilateral (_collar : Collar) (index : Fin 4) : IndexedQuadrilateral 8 :=
  if index.val = 0 then ⟨4, 5, 1, 0⟩
  else if index.val = 1 then ⟨5, 6, 2, 1⟩
  else if index.val = 2 then ⟨6, 7, 3, 2⟩
  else ⟨7, 4, 0, 3⟩

/-- Every trapezoid vertex belongs to its same retained collar strip. -/
theorem quadrilateral_inside (collar : Collar) (index : Fin 4) :
    (collar.box index).Contains (collar.vertex (collar.quadrilateral index).first) ∧
      (collar.box index).Contains (collar.vertex (collar.quadrilateral index).second) ∧
      (collar.box index).Contains (collar.vertex (collar.quadrilateral index).third) ∧
      (collar.box index).Contains (collar.vertex (collar.quadrilateral index).fourth) := by
  have rR := collar.small.le
  have neckr := collar.neck_lt_radius.le
  have neckR := collar.neck_lt_outer.le
  have negRr := Order.Arithmetic.neg_le_neg_direct rR
  have negrNeck := Order.Arithmetic.neg_le_neg_direct neckr
  have negRNeck := Order.Arithmetic.neg_le_neg_direct neckR
  have negRzero : -collar.outerRadius ≤ 0 :=
    (Order.Arithmetic.neg_lt_neg_direct collar.outer_positive).le
  have negrZero : -collar.radius ≤ 0 := (Order.Arithmetic.neg_lt_neg_direct collar.positive).le
  have negRpositiveR := negRzero.trans collar.outer_positive.le
  have negRpositiveRsmall := negRzero.trans collar.positive.le
  have negrPositiveR := negrZero.trans collar.outer_positive.le
  by_cases zero : index.val = 0
  · have same : index = 0 := Fin.ext zero
    subst index
    exact ⟨⟨Fraction.Order.Basic.le_refl _, negRpositiveR, Fraction.Order.Basic.le_refl _, negRNeck⟩,
      ⟨negRpositiveR, Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _, negRNeck⟩,
      ⟨negRpositiveRsmall, rR, negRr, negrNeck⟩, ⟨negRr, negrPositiveR, negRr, negrNeck⟩⟩
  by_cases one : index.val = 1
  · have same : index = 1 := Fin.ext one
    subst index
    exact ⟨⟨neckR, Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _, negRpositiveR⟩,
      ⟨neckR, Fraction.Order.Basic.le_refl _, negRpositiveR, Fraction.Order.Basic.le_refl _⟩,
      ⟨neckr, rR, negRpositiveRsmall, rR⟩, ⟨neckr, rR, negRr, negrPositiveR⟩⟩
  by_cases two : index.val = 2
  · have same : index = 2 := Fin.ext two
    subst index
    exact ⟨⟨negRpositiveR, Fraction.Order.Basic.le_refl _, neckR, Fraction.Order.Basic.le_refl _⟩,
      ⟨Fraction.Order.Basic.le_refl _, negRpositiveR, neckR, Fraction.Order.Basic.le_refl _⟩,
      ⟨negRr, negrPositiveR, neckr, rR⟩, ⟨negRpositiveRsmall, rR, neckr, rR⟩⟩
  have same : index = 3 := Fin.ext (by have bounded := index.isLt; omega0)
  subst index
  exact ⟨⟨Fraction.Order.Basic.le_refl _, negRNeck, negRpositiveR, Fraction.Order.Basic.le_refl _⟩,
    ⟨Fraction.Order.Basic.le_refl _, negRNeck, Fraction.Order.Basic.le_refl _, negRpositiveR⟩,
    ⟨negRr, negrNeck, negRr, negrPositiveR⟩, ⟨negRr, negrNeck, negRpositiveRsmall, rR⟩⟩

/-- The eight oriented triangles of the four retained trapezoids, with each first triangle before its second. -/
@[expose] def face (collar : Collar) (index : Fin 8) : Stokes.OrientedTriangle 8 :=
  if index.val = 0 then (collar.quadrilateral 0).firstTriangle
  else if index.val = 1 then (collar.quadrilateral 0).secondTriangle
  else if index.val = 2 then (collar.quadrilateral 1).firstTriangle
  else if index.val = 3 then (collar.quadrilateral 1).secondTriangle
  else if index.val = 4 then (collar.quadrilateral 2).firstTriangle
  else if index.val = 5 then (collar.quadrilateral 2).secondTriangle
  else if index.val = 6 then (collar.quadrilateral 3).firstTriangle
  else (collar.quadrilateral 3).secondTriangle

/-- The retained collar strip containing one original annular face. -/
@[expose] def faceStrip (index : Fin 8) : Fin 4 :=
  if index.val < 2 then 0 else if index.val < 4 then 1 else if index.val < 6 then 2 else 3

/-- All three vertices of each original annular face lie in its same retained strip. -/
theorem face_inside (collar : Collar) (index : Fin 8) :
    (collar.box (faceStrip index)).Contains (collar.vertex (collar.face index).first) ∧
      (collar.box (faceStrip index)).Contains (collar.vertex (collar.face index).second) ∧
      (collar.box (faceStrip index)).Contains (collar.vertex (collar.face index).third) := by
  by_cases zero : index.val = 0
  · have same : index = 0 := Fin.ext zero
    subst index
    have inside := collar.quadrilateral_inside 0
    exact ⟨inside.1, inside.2.1, inside.2.2.1⟩
  by_cases one : index.val = 1
  · have same : index = 1 := Fin.ext one
    subst index
    have inside := collar.quadrilateral_inside 0
    exact ⟨inside.1, inside.2.2.1, inside.2.2.2⟩
  by_cases two : index.val = 2
  · have same : index = 2 := Fin.ext two
    subst index
    have inside := collar.quadrilateral_inside 1
    exact ⟨inside.1, inside.2.1, inside.2.2.1⟩
  by_cases three : index.val = 3
  · have same : index = 3 := Fin.ext three
    subst index
    have inside := collar.quadrilateral_inside 1
    exact ⟨inside.1, inside.2.2.1, inside.2.2.2⟩
  by_cases four : index.val = 4
  · have same : index = 4 := Fin.ext four
    subst index
    have inside := collar.quadrilateral_inside 2
    exact ⟨inside.1, inside.2.1, inside.2.2.1⟩
  by_cases five : index.val = 5
  · have same : index = 5 := Fin.ext five
    subst index
    have inside := collar.quadrilateral_inside 2
    exact ⟨inside.1, inside.2.2.1, inside.2.2.2⟩
  by_cases six : index.val = 6
  · have same : index = 6 := Fin.ext six
    subst index
    have inside := collar.quadrilateral_inside 3
    exact ⟨inside.1, inside.2.1, inside.2.2.1⟩
  have same : index = 7 := Fin.ext (by have bounded := index.isLt; omega0)
  subst index
  have inside := collar.quadrilateral_inside 3
  exact ⟨inside.1, inside.2.2.1, inside.2.2.2⟩

/-- The three ordered boundary edge occurrences of one retained annular triangle. -/
@[expose] def faceEdge (collar : Collar) (index : Fin 8) (side : Fin 3) : Stokes.OrientedEdge 8 :=
  (collar.face index).edge side

/-- Both endpoints of every actual face-edge occurrence stay in that face's same retained strip. -/
theorem faceEdge_inside (collar : Collar) (index : Fin 8) (side : Fin 3) :
    (collar.box (faceStrip index)).Contains (collar.vertex (collar.faceEdge index side).start) ∧
      (collar.box (faceStrip index)).Contains (collar.vertex (collar.faceEdge index side).finish) := by
  have inside := collar.face_inside index
  unfold faceEdge Stokes.OrientedTriangle.edge
  split
  · exact ⟨inside.1, inside.2.1⟩
  · split
    · exact ⟨inside.2.1, inside.2.2⟩
    · exact ⟨inside.2.2, inside.1⟩

/-- The whole rational parameter segment of an actual retained oriented edge. -/
@[expose] def edgePoint (collar : Collar) (edge : Stokes.OrientedEdge 8) (parameter : Fraction.Rational) :
    Gaussian.Basic.Canonical :=
  Affine.line (collar.vertex edge.start) (collar.vertex edge.finish - collar.vertex edge.start) parameter

/-- Every parameter of every original annular face edge remains in its same retained strip. -/
theorem faceEdge_point_inside (collar : Collar) (index : Fin 8) (side : Fin 3)
    {parameter : Fraction.Rational} (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    (collar.box (faceStrip index)).Contains (collar.edgePoint (collar.faceEdge index side) parameter) :=
  Box.contains_line (collar.faceEdge_inside index side).1 (collar.faceEdge_inside index side).2 inside

/-- Reversing the actual oriented edge and its unit parameter preserves every original segment point. -/
theorem edgePoint_reverse (collar : Collar) (edge : Stokes.OrientedEdge 8) (parameter : Fraction.Rational) :
    collar.edgePoint edge.reverse (1 - parameter) = collar.edgePoint edge parameter := by
  apply Gaussian.Basic.ext <;>
    simp only [edgePoint, Stokes.OrientedEdge.reverse, Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1

/-- The first actual face and boundary-side occurrence in each retained internal seam, in cancellation order. -/
@[expose] def seamFirst (index : Fin 8) : Fin 8 × Fin 3 :=
  if index.val = 0 then (0, 1)
  else if index.val = 1 then (0, 2)
  else if index.val = 2 then (1, 2)
  else if index.val = 3 then (2, 1)
  else if index.val = 4 then (2, 2)
  else if index.val = 5 then (4, 1)
  else if index.val = 6 then (4, 2)
  else (6, 2)

/-- The actual opposite face and boundary-side occurrence paired with each retained seam. -/
@[expose] def seamSecond (index : Fin 8) : Fin 8 × Fin 3 :=
  if index.val = 0 then (3, 2)
  else if index.val = 1 then (1, 0)
  else if index.val = 2 then (6, 1)
  else if index.val = 3 then (5, 2)
  else if index.val = 4 then (3, 0)
  else if index.val = 5 then (7, 2)
  else if index.val = 6 then (5, 0)
  else (7, 0)

/-- Each retained seam pairs its original two face-edge occurrences with exactly opposite orientation. -/
theorem seam_opposite (collar : Collar) (index : Fin 8) :
    collar.faceEdge (seamSecond index).1 (seamSecond index).2 =
      (collar.faceEdge (seamFirst index).1 (seamFirst index).2).reverse := by
  by_cases zero : index.val = 0
  · have same : index = 0 := Fin.ext zero
    subst index
    rfl
  by_cases one : index.val = 1
  · have same : index = 1 := Fin.ext one
    subst index
    rfl
  by_cases two : index.val = 2
  · have same : index = 2 := Fin.ext two
    subst index
    rfl
  by_cases three : index.val = 3
  · have same : index = 3 := Fin.ext three
    subst index
    rfl
  by_cases four : index.val = 4
  · have same : index = 4 := Fin.ext four
    subst index
    rfl
  by_cases five : index.val = 5
  · have same : index = 5 := Fin.ext five
    subst index
    rfl
  by_cases six : index.val = 6
  · have same : index = 6 := Fin.ext six
    subst index
    rfl
  have same : index = 7 := Fin.ext (by have bounded := index.isLt; omega0)
  subst index
  rfl

/-- The exact signed parameter determinant of a retained annulus triangle. -/
@[expose] def faceArea (collar : Collar) (index : Fin 8) : Fraction.Rational :=
  let triangle := collar.face index
  let first := collar.vertex triangle.first
  let second := collar.vertex triangle.second
  let third := collar.vertex triangle.third
  (second.re - first.re) * (third.im - first.im) - (third.re - first.re) * (second.im - first.im)

/-- The retained first and second trapezoid triangles have their actual outer- and inner-side determinant factors. -/
theorem faceArea_eq (collar : Collar) (index : Fin 8) :
    collar.faceArea index =
      2 * (if index.val % 2 = 0 then collar.outerRadius else collar.radius) * (collar.outerRadius - collar.radius) := by
  have bounded := index.isLt
  by_cases zero : index.val = 0
  · have same : index = 0 := Fin.ext zero
    subst index
    change (collar.outerRadius - -collar.outerRadius) * (-collar.radius - -collar.outerRadius) -
      (collar.radius - -collar.outerRadius) * (-collar.outerRadius - -collar.outerRadius) =
      2 * collar.outerRadius * (collar.outerRadius - collar.radius)
    ring1
  by_cases one : index.val = 1
  · have same : index = 1 := Fin.ext one
    subst index
    change (collar.radius - -collar.outerRadius) * (-collar.radius - -collar.outerRadius) -
      (-collar.radius - -collar.outerRadius) * (-collar.radius - -collar.outerRadius) =
      2 * collar.radius * (collar.outerRadius - collar.radius)
    ring1
  by_cases two : index.val = 2
  · have same : index = 2 := Fin.ext two
    subst index
    change (collar.outerRadius - collar.outerRadius) * (collar.radius - -collar.outerRadius) -
      (collar.radius - collar.outerRadius) * (collar.outerRadius - -collar.outerRadius) =
      2 * collar.outerRadius * (collar.outerRadius - collar.radius)
    ring1
  by_cases three : index.val = 3
  · have same : index = 3 := Fin.ext three
    subst index
    change (collar.radius - collar.outerRadius) * (-collar.radius - -collar.outerRadius) -
      (collar.radius - collar.outerRadius) * (collar.radius - -collar.outerRadius) =
      2 * collar.radius * (collar.outerRadius - collar.radius)
    ring1
  by_cases four : index.val = 4
  · have same : index = 4 := Fin.ext four
    subst index
    change (-collar.outerRadius - collar.outerRadius) * (collar.radius - collar.outerRadius) -
      (-collar.radius - collar.outerRadius) * (collar.outerRadius - collar.outerRadius) =
      2 * collar.outerRadius * (collar.outerRadius - collar.radius)
    ring1
  by_cases five : index.val = 5
  · have same : index = 5 := Fin.ext five
    subst index
    change (-collar.radius - collar.outerRadius) * (collar.radius - collar.outerRadius) -
      (collar.radius - collar.outerRadius) * (collar.radius - collar.outerRadius) =
      2 * collar.radius * (collar.outerRadius - collar.radius)
    ring1
  by_cases six : index.val = 6
  · have same : index = 6 := Fin.ext six
    subst index
    change (-collar.outerRadius - -collar.outerRadius) * (-collar.radius - collar.outerRadius) -
      (-collar.radius - -collar.outerRadius) * (-collar.outerRadius - collar.outerRadius) =
      2 * collar.outerRadius * (collar.outerRadius - collar.radius)
    ring1
  have same : index = 7 := Fin.ext (by omega0)
  subst index
  change (-collar.radius - -collar.outerRadius) * (collar.radius - collar.outerRadius) -
    (-collar.radius - -collar.outerRadius) * (-collar.radius - collar.outerRadius) =
      2 * collar.radius * (collar.outerRadius - collar.radius)
  ring1

/-- Every actual annular face has strictly positive signed parameter orientation. -/
theorem faceArea_positive (collar : Collar) (index : Fin 8) : 0 < collar.faceArea index := by
  rw [collar.faceArea_eq index]
  have radiusPositive : 0 < (if index.val % 2 = 0 then collar.outerRadius else collar.radius) := by
    split
    · exact collar.outer_positive
    · exact collar.positive
  exact Order.Arithmetic.mul_pos_direct
    (Order.Arithmetic.mul_pos_direct (by decide) radiusPositive)
    (Order.Arithmetic.sub_pos_direct collar.small)

/-- The annular triangulation with exact opposite-edge incidence cancellation. -/
@[expose] def mesh (collar : Collar) : Stokes.Triangulation 8 8 := EdgeCancellation.triangulateFaces collar.face

/-- The retained exterior and interior cycles, interleaved in their actual incidence-scan order. -/
theorem mesh_boundary (collar : Collar) : collar.mesh.boundary =
    [⟨4, 5⟩, ⟨1, 0⟩, ⟨5, 6⟩, ⟨2, 1⟩, ⟨6, 7⟩, ⟨3, 2⟩, ⟨7, 4⟩, ⟨0, 3⟩] := rfl

/-- The annulus retains four radial seams and four original trapezoid diagonals. -/
theorem mesh_internalCount (collar : Collar) : collar.mesh.internalEdges.length = 8 := rfl

/-- The actual cancelled internal-edge bank consists precisely of the first occurrences of those same eight seams. -/
theorem mesh_internalEdges (collar : Collar) : collar.mesh.internalEdges =
    [collar.faceEdge (seamFirst 0).1 (seamFirst 0).2, collar.faceEdge (seamFirst 1).1 (seamFirst 1).2,
      collar.faceEdge (seamFirst 2).1 (seamFirst 2).2, collar.faceEdge (seamFirst 3).1 (seamFirst 3).2,
      collar.faceEdge (seamFirst 4).1 (seamFirst 4).2, collar.faceEdge (seamFirst 5).1 (seamFirst 5).2,
      collar.faceEdge (seamFirst 6).1 (seamFirst 6).2, collar.faceEdge (seamFirst 7).1 (seamFirst 7).2] := rfl

/-- Fill the original inner square before the same eight annular faces, retaining all eight original vertices. -/
@[expose] def filledFace (collar : Collar) (index : Fin 10) : Stokes.OrientedTriangle 8 :=
  if index.val = 0 then ⟨0, 1, 2⟩
  else if index.val = 1 then ⟨0, 2, 3⟩
  else if index.val = 2 then collar.face 0
  else if index.val = 3 then collar.face 1
  else if index.val = 4 then collar.face 2
  else if index.val = 5 then collar.face 3
  else if index.val = 6 then collar.face 4
  else if index.val = 7 then collar.face 5
  else if index.val = 8 then collar.face 6
  else collar.face 7

/-- The filled square triangulation cancels the original cap's four sides against the annulus's interior cycle. -/
@[expose] def filledMesh (collar : Collar) : Stokes.Triangulation 8 10 :=
  EdgeCancellation.triangulateFaces collar.filledFace

/-- Filling the actual inner cap leaves precisely the original outer square's four positive sides. -/
theorem filledMesh_boundary (collar : Collar) : collar.filledMesh.boundary =
    [⟨4, 5⟩, ⟨5, 6⟩, ⟨6, 7⟩, ⟨7, 4⟩] := rfl

/-- The filled cap and annulus retain all thirteen actual interior seam pairs. -/
theorem filledMesh_internalCount (collar : Collar) : collar.filledMesh.internalEdges.length = 13 := rfl

end Purelib.Geometry.Rational.Box.Square.Collar
