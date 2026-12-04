module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Orientation
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Outward orientation of local implicit section faces

The original tetrahedral basis determinant selects the cyclic direction.
The edge keys keep their negative-to-positive orientation even when the
cyclic order of a triangle reverses. Reference-vertex determinants certify
the normal direction on the original affine section.
-/

namespace Purelib.Geometry.Surfaces.Implicit.EdgeRoot

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Tetrahedron
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {ambientCount : Nat} {values : Fin ambientCount → Rational}

/-- Evaluate the actual ordered tetrahedron's orientation determinant. -/
@[expose] public def tetrahedronDeterminant (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational) : Rational :=
  orientationDeterminant (fun index => positions (tetrahedron index))

/-- Read the signed geometric orientation of the three actual section keys from a reference vertex. -/
@[expose] public def faceOrientation (positions : Fin ambientCount → Vector3 Rational)
    (reference : Vector3 Rational) (face : Fin 3 → EdgeRoot values) : Rational :=
  referenceDeterminant reference ((face 0).position positions) ((face 1).position positions)
    ((face 2).position positions)

/-- The original reference orientation negates when the final two triangle keys swap. -/
private theorem cyclic_orientation (positions : Fin ambientCount → Vector3 Rational)
    (reference : Vector3 Rational) (keys face : Fin 3 → EdgeRoot values) (forward : Bool)
    (order : face 0 = keys 0 ∧ face 1 = keys (if forward then 1 else 2) ∧
      face 2 = keys (if forward then 2 else 1)) :
    faceOrientation positions reference face =
      if forward then faceOrientation positions reference keys else -faceOrientation positions reference keys := by
  unfold faceOrientation
  rewrite [order.1, order.2.1, order.2.2]
  cases forward
  · exact referenceDeterminant_reverse _ _ _ _
  · rfl

/-- A nonzero determinant outside the positive branch is strictly negative. -/
private theorem negative_det {determinant : Rational} (nonzero : determinant ≠ 0)
    (notPositive : ¬ (0 < determinant)) : determinant < 0 := by
  have weak := Arithmetic.le_of_not_gt_direct notPositive
  exact ⟨weak, fun reverse => nonzero (Basic.le_antisymm _ _ weak reverse)⟩

/-- Negating a strictly negative rational gives a strictly positive value. -/
private theorem neg_positive {value : Rational} (negative : value < 0) : 0 < -value := by
  have positive := Arithmetic.neg_lt_neg_direct negative
  rewrite [neg_zero] at positive
  exact positive

/-- Negating a strictly positive rational gives a strictly negative value. -/
private theorem neg_negative {value : Rational} (positive : 0 < value) : -value < 0 := by
  have negative := Arithmetic.neg_lt_neg_direct positive
  rewrite [neg_zero] at negative
  exact negative

/-- The raw negative-apex triangle retains the positive product of its three actual edge clocks. -/
private theorem negative_triangle_factor (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => values (tetrahedron index))) :
    let keys := triangle tetrahedron cut
    let reference := positions (tetrahedron 0)
    faceOrientation positions reference keys =
      ((keys 0).clock * (keys 1).clock * (keys 2).clock) * tetrahedronDeterminant tetrahedron positions := by
  let keys := triangle tetrahedron cut
  let reference := positions (tetrahedron 0)
  have point (index : Fin 3) : (keys index).position positions =
      edgePoint reference (positions (tetrahedron index.succ)) (keys index).clock :=
    triangle_position_at_clock tetrahedron positions cut index
  change referenceDeterminant reference ((keys 0).position positions) ((keys 1).position positions)
    ((keys 2).position positions) = _
  rewrite [point 0, point 1, point 2]
  exact cone_triangle_determinant reference (positions (tetrahedron 1)) (positions (tetrahedron 2))
    (positions (tetrahedron 3)) (keys 0).clock (keys 1).clock (keys 2).clock

/-- The raw positive-apex triangle keeps the complementary clocks from the same apex. -/
private theorem positive_triangle_factor (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => -values (tetrahedron index))) :
    let keys := positiveTriangle tetrahedron cut
    let reference := positions (tetrahedron 0)
    faceOrientation positions reference keys =
      ((1 - (keys 0).clock) * (1 - (keys 1).clock) * (1 - (keys 2).clock)) *
        tetrahedronDeterminant tetrahedron positions := by
  let keys := positiveTriangle tetrahedron cut
  let reference := positions (tetrahedron 0)
  have point (index : Fin 3) : (keys index).position positions =
      edgePoint reference (positions (tetrahedron index.succ)) (1 - (keys index).clock) :=
    (positiveTriangle_position_at_clock tetrahedron positions cut index).trans
      (edgePoint_reverse (positions (tetrahedron index.succ)) reference (keys index).clock).symm
  change referenceDeterminant reference ((keys 0).position positions) ((keys 1).position positions)
    ((keys 2).position positions) = _
  rewrite [point 0, point 1, point 2]
  exact cone_triangle_determinant reference (positions (tetrahedron 1)) (positions (tetrahedron 2))
    (positions (tetrahedron 3)) (1 - (keys 0).clock) (1 - (keys 1).clock) (1 - (keys 2).clock)

/-- Select the cyclic order of a negative-apex section from the actual basis orientation. -/
public def outwardTriangle (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => values (tetrahedron index))) : Fin 3 → EdgeRoot values :=
  triangleFace tetrahedron cut (decide (0 < tetrahedronDeterminant tetrahedron positions))

/-- The negative-apex oriented face uses the cyclic order selected by its actual determinant. -/
public theorem outwardTriangle_eq (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => values (tetrahedron index))) :
    outwardTriangle tetrahedron positions cut =
      triangleFace tetrahedron cut (decide (0 < tetrahedronDeterminant tetrahedron positions)) := (rfl)

/-- The selected face has its normal oriented away from the original negative apex. -/
public theorem outwardTriangle_away (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => values (tetrahedron index)))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) :
    0 < faceOrientation positions (positions (tetrahedron 0)) (outwardTriangle tetrahedron positions cut) := by
  let keys := triangle tetrahedron cut
  let reference := positions (tetrahedron 0)
  let determinant := tetrahedronDeterminant tetrahedron positions
  let forward := decide (0 < determinant)
  have oriented := cyclic_orientation positions reference keys (triangleFace tetrahedron cut forward) forward
    (triangleFace_keys tetrahedron cut forward)
  have clocks := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (keys 0).clock_inside.1 (keys 1).clock_inside.1) (keys 2).clock_inside.1
  change 0 < faceOrientation positions reference (triangleFace tetrahedron cut forward)
  rewrite [oriented, negative_triangle_factor tetrahedron positions cut]
  by_cases positive : 0 < determinant
  · have selected : forward = true := decide_eq_true positive
    rewrite [selected]
    exact Arithmetic.mul_pos_direct clocks positive
  · have selected : forward = false := decide_eq_false positive
    rewrite [selected]
    exact neg_positive (Arithmetic.mul_neg_of_pos_of_neg_direct clocks (negative_det nonzero positive))

/-- Select the cyclic order of a positive-apex section from the actual basis orientation. -/
public def outwardPositiveTriangle (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => -values (tetrahedron index))) : Fin 3 → EdgeRoot values :=
  positiveTriangleFace tetrahedron cut (!(decide (0 < tetrahedronDeterminant tetrahedron positions)))

/-- The positive-apex oriented face uses the opposite cyclic convention at the same determinant. -/
public theorem outwardPositiveTriangle_eq (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => -values (tetrahedron index))) :
    outwardPositiveTriangle tetrahedron positions cut =
      positiveTriangleFace tetrahedron cut (!(decide (0 < tetrahedronDeterminant tetrahedron positions))) := (rfl)

/-- The selected face has its normal oriented towards the original positive apex. -/
public theorem outwardPositiveTriangle_towards (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => -values (tetrahedron index)))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) :
    faceOrientation positions (positions (tetrahedron 0))
      (outwardPositiveTriangle tetrahedron positions cut) < 0 := by
  let keys := positiveTriangle tetrahedron cut
  let reference := positions (tetrahedron 0)
  let determinant := tetrahedronDeterminant tetrahedron positions
  let forward := !(decide (0 < determinant))
  have oriented := cyclic_orientation positions reference keys (positiveTriangleFace tetrahedron cut forward)
    forward (positiveTriangleFace_keys tetrahedron cut forward)
  have clocks := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct (keys 0).clock_inside.2)
      (Arithmetic.sub_pos_direct (keys 1).clock_inside.2)) (Arithmetic.sub_pos_direct (keys 2).clock_inside.2)
  change faceOrientation positions reference (positiveTriangleFace tetrahedron cut forward) < 0
  rewrite [oriented, positive_triangle_factor tetrahedron positions cut]
  by_cases positive : 0 < determinant
  · have selected : forward = false := congrArg Bool.not (decide_eq_true positive)
    rewrite [selected]
    exact neg_negative (Arithmetic.mul_pos_direct clocks positive)
  · have selected : forward = true := congrArg Bool.not (decide_eq_false positive)
    rewrite [selected]
    exact Arithmetic.mul_neg_of_pos_of_neg_direct clocks (negative_det nonzero positive)

/-- Both fixed-diagonal triangles have positive clock factors multiplying the same tetrahedral determinant. -/
private theorem quadrilateral_factors (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) :
    let keys := quadrilateral tetrahedron cut
    let reference := positions (tetrahedron 0)
    let determinant := tetrahedronDeterminant tetrahedron positions
    referenceDeterminant reference ((keys 0).position positions) ((keys 1).position positions)
        ((keys 3).position positions) = ((keys 0).clock * (keys 1).clock * (1 - (keys 3).clock)) * determinant ∧
      referenceDeterminant reference ((keys 0).position positions) ((keys 3).position positions)
        ((keys 2).position positions) = ((keys 0).clock * (keys 3).clock * (1 - (keys 2).clock)) * determinant := by
  let keys := quadrilateral tetrahedron cut
  let vertex := fun index => positions (tetrahedron index)
  have point (index : Fin 4) : (keys index).position positions =
      edgePoint (vertex (Quadrilateral.endpoints index).1) (vertex (Quadrilateral.endpoints index).2)
        (keys index).clock :=
    quadrilateral_position_at_clock tetrahedron positions cut index
  dsimp only
  rewrite [point 0, point 1, point 2, point 3, Quadrilateral.endpoints_eq.1, Quadrilateral.endpoints_eq.2.1,
    Quadrilateral.endpoints_eq.2.2.1, Quadrilateral.endpoints_eq.2.2.2]
  exact ⟨quadrilateral_first_determinant (vertex 0) (vertex 1) (vertex 2) (vertex 3)
      (keys 0).clock (keys 1).clock (keys 3).clock,
    quadrilateral_second_determinant (vertex 0) (vertex 1) (vertex 2) (vertex 3)
      (keys 0).clock (keys 3).clock (keys 2).clock⟩

/-- Select the shared cyclic orientation of the two actual diagonal triangles. -/
public def outwardQuadrilateral (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) : Fin 2 → Fin 3 → EdgeRoot values :=
  quadrilateralFaces tetrahedron cut (decide (0 < tetrahedronDeterminant tetrahedron positions))

/-- Both quadrilateral faces use the cyclic convention selected by the same actual determinant. -/
public theorem outwardQuadrilateral_eq (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) :
    outwardQuadrilateral tetrahedron positions cut =
      quadrilateralFaces tetrahedron cut (decide (0 < tetrahedronDeterminant tetrahedron positions)) := (rfl)

/-- Both selected faces have their normals oriented away from the first original negative vertex. -/
public theorem outwardQuadrilateral_away (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : Quadrilateral (fun index => values (tetrahedron index)))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) (face : Fin 2) :
    0 < faceOrientation positions (positions (tetrahedron 0))
      (outwardQuadrilateral tetrahedron positions cut face) := by
  let keys := quadrilateral tetrahedron cut
  let reference := positions (tetrahedron 0)
  let determinant := tetrahedronDeterminant tetrahedron positions
  let forward := decide (0 < determinant)
  have factors := quadrilateral_factors tetrahedron positions cut
  have firstClocks := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (keys 0).clock_inside.1 (keys 1).clock_inside.1)
      (Arithmetic.sub_pos_direct (keys 3).clock_inside.2)
  have secondClocks := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (keys 0).clock_inside.1 (keys 3).clock_inside.1)
      (Arithmetic.sub_pos_direct (keys 2).clock_inside.2)
  have faces : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  change 0 < faceOrientation positions reference (quadrilateralFaces tetrahedron cut forward face)
  by_cases positive : 0 < determinant
  · have selected : forward = true := decide_eq_true positive
    rewrite [selected]
    rcases faces face with rfl | rfl
    · have order := quadrilateralFaces_first tetrahedron cut true
      unfold faceOrientation
      rewrite [order.1, order.2.1, order.2.2]
      exact factors.1.symm ▸ Arithmetic.mul_pos_direct firstClocks positive
    · have order := quadrilateralFaces_second tetrahedron cut true
      unfold faceOrientation
      rewrite [order.1, order.2.1, order.2.2]
      exact factors.2.symm ▸ Arithmetic.mul_pos_direct secondClocks positive
  · have selected : forward = false := decide_eq_false positive
    have negative := negative_det nonzero positive
    rewrite [selected]
    rcases faces face with rfl | rfl
    · have order := quadrilateralFaces_first tetrahedron cut false
      unfold faceOrientation
      rewrite [order.1, order.2.1, order.2.2, referenceDeterminant_reverse]
      exact (congrArg Neg.neg factors.2).symm ▸
        neg_positive (Arithmetic.mul_neg_of_pos_of_neg_direct secondClocks negative)
    · have order := quadrilateralFaces_second tetrahedron cut false
      unfold faceOrientation
      rewrite [order.1, order.2.1, order.2.2, referenceDeterminant_reverse]
      exact (congrArg Neg.neg factors.1).symm ▸
        neg_positive (Arithmetic.mul_neg_of_pos_of_neg_direct firstClocks negative)

end Purelib.Geometry.Surfaces.Implicit.EdgeRoot
