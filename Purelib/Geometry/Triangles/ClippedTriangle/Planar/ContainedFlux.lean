module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedArea
import Purelib.Geometry.Rational.Box.Interior.Transport
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundaryExclusion
-- Read the retained original-boundary constructor's indexed source and cyclic slot.
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Boundary occurrences for a contained box -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Interior
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

private theorem affine_zero_gradient (box : Box) (p : Canonical) (inside : box.StrictContains p)
    (a b : Rational)
    (nonnegative : ∀ q : Canonical, box.Contains q →
      0 ≤ a * (q.re - p.re) + b * (q.im - p.im)) : a = 0 ∧ b = 0 := by
  let gap := strictCoordinateGap box p
  have gapPos : 0 < gap := strictCoordinateGap_pos inside
  let r : Rational := gap * (1 / 2)
  have rPos : 0 < r := Arithmetic.mul_pos_direct gapPos (by decide)
  have rSmall : r < gap := by
    have h := Arithmetic.mul_lt_mul_of_pos_left_direct gapPos (show (1 / 2 : Rational) < 1 by decide)
    exact h.trans_eq (by ring1)
  have negR : -r ≤ 0 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    have eq : (0 : Rational) - -r = r := by ring1
    rw [eq]
    exact rPos.le
  have nearXplus : box.Contains ⟨p.re + r, p.im⟩ := by
    apply (strictContains_of_near (box := box) (point := p) (radius := r) rSmall ?_).contains
    have x : p.re + r - p.re = r := by ring1
    have y : p.im - p.im = 0 := by ring1
    rw [x, y]
    exact ⟨negR.trans rPos.le, le_rfl, negR, rPos.le⟩
  have nearXminus : box.Contains ⟨p.re - r, p.im⟩ := by
    apply (strictContains_of_near (box := box) (point := p) (radius := r) rSmall ?_).contains
    have x : p.re - r - p.re = -r := by ring1
    have y : p.im - p.im = 0 := by ring1
    rw [x, y]
    exact ⟨le_rfl, negR.trans rPos.le, negR, rPos.le⟩
  have nearYplus : box.Contains ⟨p.re, p.im + r⟩ := by
    apply (strictContains_of_near (box := box) (point := p) (radius := r) rSmall ?_).contains
    have x : p.re - p.re = 0 := by ring1
    have y : p.im + r - p.im = r := by ring1
    rw [x, y]
    exact ⟨negR, rPos.le, negR.trans rPos.le, le_rfl⟩
  have nearYminus : box.Contains ⟨p.re, p.im - r⟩ := by
    apply (strictContains_of_near (box := box) (point := p) (radius := r) rSmall ?_).contains
    have x : p.re - p.re = 0 := by ring1
    have y : p.im - r - p.im = -r := by ring1
    rw [x, y]
    exact ⟨negR, rPos.le, le_rfl, negR.trans rPos.le⟩
  have xp := nonnegative ⟨p.re + r, p.im⟩ nearXplus
  have xm := nonnegative ⟨p.re - r, p.im⟩ nearXminus
  have yp := nonnegative ⟨p.re, p.im + r⟩ nearYplus
  have ym := nonnegative ⟨p.re, p.im - r⟩ nearYminus
  have xpos : 0 ≤ r * a := by
    exact xp.trans_eq (by dsimp only; ring1)
  have xneg : r * a ≤ 0 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    exact xm.trans_eq (by dsimp only; ring1)
  have ypos : 0 ≤ r * b := by
    exact yp.trans_eq (by dsimp only; ring1)
  have yneg : r * b ≤ 0 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    exact ym.trans_eq (by dsimp only; ring1)
  exact ⟨ExplicitField.eq_zero_of_mul_eq_zero_left rPos.ne' (Basic.le_antisymm _ _ xneg xpos),
    ExplicitField.eq_zero_of_mul_eq_zero_left rPos.ne' (Basic.le_antisymm _ _ yneg ypos)⟩

/-- An original triangle edge line cannot meet the strict interior of a contained box.

The original triangle has nonzero signed determinant, and all four original
box corners lie on that triangle. The line is the first cyclic edge line;
its endpoints need not belong to the box.
-/
private theorem contained_first_edge_avoids_strict (box : Box) (proper : box.Proper)
    (first second third : Canonical)
    (corners : ∀ i : Fin 4, FaceContains ⟨first, second, third⟩ (point (Corners.sideStart box i)))
    (areaNonzero : side (point third) (point first) (point second) ≠ 0)
    (query : Canonical) (onLine : side (point query) (point first) (point second) = 0) :
    ¬ box.StrictContains query := by
  intro inside
  let d := side (point third) (point first) (point second)
  have sq : 0 ≤ d * d := by
    have h := Arithmetic.sq_nonneg_direct d
    exact h.trans_eq (by ring1)
  have memberSide (q : Canonical) (member : FaceContains ⟨first, second, third⟩ (point q)) :
      0 ≤ d * side (point q) (point first) (point second) := by
    obtain ⟨u, v, w, hu, hv, hw, sum, reading⟩ := member
    have uEq : u = 1 - v - w := by
      calc
        u = (u + v + w) - v - w := by ring1
        _ = _ := by rw [sum]
    have sideEq : side (point q) (point first) (point second) = w * d := by
      rw [← reading, uEq]
      dsimp only [d, side, positionDeterminant, displacement, Affine.affineCombinationThree]
      ring1
    rw [sideEq]
    exact (Arithmetic.mul_nonneg_direct hw sq).trans_eq (by ring1)
  let a := d * (first.im - second.im)
  let b := d * (second.re - first.re)
  have nonnegative (q : Canonical) (contained : box.Contains q) :
      0 ≤ a * (q.re - query.re) + b * (q.im - query.im) := by
    have bound := memberSide q (box_inside_triangle box proper ⟨first, second, third⟩ corners q contained)
    have eq : d * side (point q) (point first) (point second) =
        a * (q.re - query.re) + b * (q.im - query.im) := by
      have zero := onLine
      dsimp only [side, positionDeterminant, displacement, point] at zero ⊢
      dsimp only [a, b]
      calc
        _ = (d * (first.im - second.im) * (q.re - query.re) +
          d * (second.re - first.re) * (q.im - query.im)) +
          d * ((second.re - first.re) * (query.im - first.im) -
            (query.re - first.re) * (second.im - first.im)) := by ring1
        _ = _ := by rw [zero]; ring1
    exact bound.trans_eq eq
  have gradient := affine_zero_gradient box query inside a b nonnegative
  have dy : first.im - second.im = 0 :=
    ExplicitField.eq_zero_of_mul_eq_zero_left areaNonzero gradient.1
  have dyReverse : second.im - first.im = 0 := by
    calc
      _ = -(first.im - second.im) := by ring1
      _ = 0 := by rw [dy]; ring1
  have dx : second.re - first.re = 0 :=
    ExplicitField.eq_zero_of_mul_eq_zero_left areaNonzero gradient.2
  apply areaNonzero
  change (second.re - first.re) * (third.im - first.im) -
    (third.re - first.re) * (second.im - first.im) = 0
  rw [dx, dyReverse]
  ring1

private theorem segment_on_line {query first last : Canonical}
    (position : DiagonalCrossing.SegmentPosition query first last) :
    side (point query) (point first) (point last) = 0 := by
  rw [← position.reading]
  dsimp only [side, positionDeterminant, displacement, Affine.affineCombination]
  ring1

private theorem original_edge_avoids_strict (box : Box) (proper : box.Proper)
    (face : CoordinateTriangle)
    (corners : ∀ i : Fin 4, FaceContains face (point (Corners.sideStart box i)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (original : Fin 3) (query : Canonical)
    (position : DiagonalCrossing.SegmentPosition query
      (sourceCoordinates [face] (originalBoundarySide face original).val).1
      (sourceCoordinates [face] (originalBoundarySide face original).val).2) :
    ¬ box.StrictContains query := by
  have det : side (point face.third) (point face.first) (point face.second) ≠ 0 := by
    intro zero
    apply nonzero
    rw [signed_determinant]
    change positionDeterminant (displacement (point face.first) (point face.second))
      (displacement (point face.first) (point face.third)) = 0 at zero
    rw [zero]
    decide
  change DiagonalCrossing.SegmentPosition query
    (sourceCoordinates [face] (originalBoundarySource face original)).1
    (sourceCoordinates [face] (originalBoundarySource face original)).2 at position
  rw [originalBoundarySource_coordinates] at position
  revert position
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) original
  · intro position
    exact contained_first_edge_avoids_strict box proper face.first face.second face.third
      corners det query (segment_on_line position)
  · intro position
    have rotatedCorners : ∀ i : Fin 4, FaceContains ⟨face.second, face.third, face.first⟩
        (point (Corners.sideStart box i)) := fun i => (corners i).rotate
    have rotatedDet : side (point face.first) (point face.second) (point face.third) ≠ 0 := by
      intro zero
      apply det
      dsimp only [side, positionDeterminant, displacement] at zero ⊢
      calc
        _ = _ := by ring1
        _ = 0 := zero
    exact contained_first_edge_avoids_strict box proper face.second face.third face.first
      rotatedCorners rotatedDet query (segment_on_line position)
  · intro position
    have rotatedCorners : ∀ i : Fin 4, FaceContains ⟨face.third, face.first, face.second⟩
        (point (Corners.sideStart box i)) := fun i => (corners i).rotate.rotate
    have rotatedDet : side (point face.second) (point face.third) (point face.first) ≠ 0 := by
      intro zero
      apply det
      dsimp only [side, positionDeterminant, displacement] at zero ⊢
      calc
        _ = _ := by ring1
        _ = 0 := zero
    exact contained_first_edge_avoids_strict box proper face.third face.first face.second
      rotatedCorners rotatedDet query (segment_on_line position)

/-- Each original corner of a vertexwise contained triangle lies in the box. -/
private theorem coordinateCorner_contained {box : Box} {triangle : CoordinateTriangle}
    (contained : VertexwiseContained box triangle) (corner : Fin 3) :
    box.Contains (coordinateCorner triangle corner) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) corner
  · exact contained.1
  · exact contained.2.1
  · exact contained.2.2

/-- Both endpoints of a selected original-boundary occurrence lie on the closed box boundary.

The same original leaf, corner indices and boundary occurrence are retained.
The proper box lies in the nondegenerate original triangle through its four
corner witnesses. Collapsed occurrences and box-corner ties are included;
the two endpoints are not yet asserted to share a supporting side.
-/
theorem FilteredIncidence.contained_boundary_endpoints {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains face (point (Corners.sideStart box i)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (item : IndexedSide (boxLineSequence box face).leaves) (member : item ∈ work.boundarySides) :
    let ends := sourceCoordinates (boxLineSequence box face).leaves item.val
    (box.Contains ends.1 ∧ ¬ box.StrictContains ends.1) ∧
      (box.Contains ends.2 ∧ ¬ box.StrictContains ends.2) := by
  obtain ⟨inBank, selected⟩ := (work.mem_boundarySides item).mp member
  obtain ⟨original, inOriginal⟩ := (boundaryBank_mem work.incidence item).mp inBank
  have positions := work.incidence.boundarySides_positions original item inOriginal
  have contained := (work.selectedIndex_contained item.val.source).mp selected
  have endsInside : box.Contains (sourceCoordinates (boxLineSequence box face).leaves item.val).1 ∧
      box.Contains (sourceCoordinates (boxLineSequence box face).leaves item.val).2 :=
    ⟨coordinateCorner_contained contained item.val.first, coordinateCorner_contained contained item.val.last⟩
  exact ⟨⟨endsInside.1, positions.1.elim (original_edge_avoids_strict box proper face corners nonzero original _)⟩,
    ⟨endsInside.2, positions.2.elim (original_edge_avoids_strict box proper face corners nonzero original _)⟩⟩

/-- Every point on a selected original-boundary descendant avoids the strict box interior.

The query position composes with both retained endpoint positions on the same
original triangle edge. This includes collapsed descendants and their endpoints.
-/
theorem FilteredIncidence.contained_boundary_segment {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains face (point (Corners.sideStart box i)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (item : IndexedSide (boxLineSequence box face).leaves) (member : item ∈ work.boundarySides)
    (query : Canonical) (position : DiagonalCrossing.SegmentPosition query
      (sourceCoordinates (boxLineSequence box face).leaves item.val).1
      (sourceCoordinates (boxLineSequence box face).leaves item.val).2) :
    ¬ box.StrictContains query := by
  obtain ⟨inBank, _⟩ := (work.mem_boundarySides item).mp member
  obtain ⟨original, inOriginal⟩ := (boundaryBank_mem work.incidence item).mp inBank
  obtain ⟨⟨first⟩, ⟨last⟩⟩ := work.incidence.boundarySides_positions original item inOriginal
  exact original_edge_avoids_strict box proper face corners nonzero original query
    (position.compose first last)

/-- Both endpoints of a selected original-boundary occurrence share a box side.

The midpoint of the actual descendant remains on its original triangle edge.
Its exclusion from the strict box interior, together with closed membership of
both endpoints, gives a common zero inward distance, including collapsed sides
and corner ties.
-/
theorem FilteredIncidence.contained_boundary_same_support {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ i : Fin 4, FaceContains face (point (Corners.sideStart box i)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (item : IndexedSide (boxLineSequence box face).leaves) (member : item ∈ work.boundarySides) :
    ∃ boundary : Fin 4, sideSupport item boundary := by
  let ends := sourceCoordinates (boxLineSequence box face).leaves item.val
  let middle : Canonical := ⟨(ends.1.re + ends.2.re) * (1 / 2),
    (ends.1.im + ends.2.im) * (1 / 2)⟩
  have position : DiagonalCrossing.SegmentPosition middle ends.1 ends.2 := by
    refine ⟨1 / 2, by decide, by decide, ?_⟩
    have half : (1 : Rational) - 1 / 2 = 1 / 2 := by decide
    apply Point.ext <;> dsimp only [Affine.affineCombination, middle, point] <;> rw [half] <;> ring1
  have avoids : ¬ box.StrictContains middle :=
    work.contained_boundary_segment proper corners nonzero item member middle position
  have inside := work.contained_boundary_endpoints proper corners nonzero item member
  have halfIdentity (x : Rational) : x = x * (1 / 2) + x * (1 / 2) := by
    calc
      x = x * ((1 / 2 : Rational) + 1 / 2) := by
        have double : (1 / 2 : Rational) + 1 / 2 = 1 := by decide
        rw [double]
        ring1
      _ = _ := by ring1
  have lowerAverage (a b c : Rational) : (a + b) * (1 / 2) - c =
      ((a - c) + (b - c)) * (1 / 2) := by
    conv_lhs => rw [halfIdentity c]
    ring1
  have upperAverage (a b c : Rational) : c - (a + b) * (1 / 2) =
      ((c - a) + (c - b)) * (1 / 2) := by
    conv_lhs => rw [halfIdentity c]
    ring1
  have average (boundary : Fin 4) : sideDistance box boundary middle =
      (sideDistance box boundary ends.1 + sideDistance box boundary ends.2) * (1 / 2) := by
    revert boundary
    refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
      (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s)
    · change (ends.1.im + ends.2.im) * (1 / 2) - box.yLower = _
      exact lowerAverage _ _ _
    · change box.xUpper - (ends.1.re + ends.2.re) * (1 / 2) = _
      exact upperAverage _ _ _
    · change box.yUpper - (ends.1.im + ends.2.im) * (1 / 2) = _
      exact upperAverage _ _ _
    · change (ends.1.re + ends.2.re) * (1 / 2) - box.xLower = _
      exact lowerAverage _ _ _
  let _ : (boundary : Fin 4) → Decidable (sideSupport item boundary) := fun boundary => by
    unfold sideSupport
    infer_instance
  have positive (boundary : Fin 4) (unsupported : ¬ sideSupport item boundary) :
      0 < sideDistance box boundary middle := by
    have first : 0 ≤ sideDistance box boundary ends.1 :=
      sideDistance_nonnegative box boundary ends.1 inside.1.1
    have last : 0 ≤ sideDistance box boundary ends.2 :=
      sideDistance_nonnegative box boundary ends.2 inside.2.1
    have sumPositive : 0 < sideDistance box boundary ends.1 + sideDistance box boundary ends.2 := by
      by_cases zero : sideDistance box boundary ends.1 = 0
      · have other : sideDistance box boundary ends.2 ≠ 0 := by
          intro h
          exact unsupported ⟨zero, h⟩
        exact Arithmetic.add_pos_of_nonneg_of_pos_direct first (lt_of_le_of_ne last (Ne.symm other))
      · exact Arithmetic.add_pos_of_pos_of_nonneg_direct (lt_of_le_of_ne first (Ne.symm zero)) last
    rw [average]
    exact Arithmetic.mul_pos_direct sumPositive (by decide)
  by_cases h0 : sideSupport item 0
  · exact ⟨0, h0⟩
  · by_cases h1 : sideSupport item 1
    · exact ⟨1, h1⟩
    · by_cases h2 : sideSupport item 2
      · exact ⟨2, h2⟩
      · by_cases h3 : sideSupport item 3
        · exact ⟨3, h3⟩
        · apply False.elim
          apply avoids
          exact ⟨Arithmetic.lt_of_sub_pos_direct (positive 3 h3),
            Arithmetic.lt_of_sub_pos_direct (positive 1 h1),
            Arithmetic.lt_of_sub_pos_direct (positive 0 h0),
            Arithmetic.lt_of_sub_pos_direct (positive 2 h2)⟩

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
