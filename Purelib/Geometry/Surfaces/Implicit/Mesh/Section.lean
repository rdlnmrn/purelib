module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Quadrilateral
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Triangle
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Edge
public import Purelib.Topology.Mesh.IndexedQuadrilaterals
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original edge keys of local implicit section faces

Triangle and quadrilateral section corners use their original tetrahedral
edge endpoints. The quadrilateral uses the existing diagonal subdivision,
with the two source triangles and their original corner order retained.
-/

namespace Purelib.Geometry.Surfaces.Implicit.EdgeRoot

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space.Tetrahedron (TriangleSection Quadrilateral)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {ambientCount : Nat} {values : Fin ambientCount → Rational}

/-- The original ambient edge of a triangular section corner. -/
@[expose] public def triangle (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : TriangleSection (fun index => values (tetrahedron index))) (corner : Fin 3) : EdgeRoot values :=
  ofTetrahedron tetrahedron 0 corner.succ cut.negative (cut.positive corner)

/-- The negative-apex section key connects the original apex to its original tail vertex. -/
public theorem triangle_endpoints (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : TriangleSection (fun index => values (tetrahedron index))) (corner : Fin 3) :
    let key := triangle tetrahedron cut corner
    key.val.start = tetrahedron 0 ∧ key.val.finish = tetrahedron corner.succ :=
  ofTetrahedron_endpoints tetrahedron 0 corner.succ cut.negative (cut.positive corner)

/-- The triangular section's original corner position reads its ambient edge key. -/
public theorem triangle_position (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => values (tetrahedron index))) (corner : Fin 3) :
    (cut.corner corner).position (fun index => positions (tetrahedron index)) =
      (triangle tetrahedron cut corner).position positions :=
  position_of_weights tetrahedron positions 0 corner.succ cut.negative (cut.positive corner) _
    (cut.corner_weight corner)

/-- The original triangle key reads the affine ray from its negative apex. -/
public theorem triangle_position_at_clock (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => values (tetrahedron index))) (corner : Fin 3) :
    let key := triangle tetrahedron cut corner
    key.position positions =
      Vector3.add (Vector3.scale (1 - key.clock) (positions (tetrahedron 0)))
        (Vector3.scale key.clock (positions (tetrahedron corner.succ))) :=
  position_at_tetrahedron_edge tetrahedron positions 0 corner.succ cut.negative (cut.positive corner)

/-- The original edge for a positive-apex section keeps its direction from the negative tail to the apex. -/
@[expose] public def positiveTriangle (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : TriangleSection (fun index => -values (tetrahedron index))) (corner : Fin 3) : EdgeRoot values :=
  ofTetrahedron tetrahedron corner.succ 0 (cut.tail_negative corner) cut.apex_positive

/-- The positive-apex section key connects its original negative tail vertex to the apex. -/
public theorem positiveTriangle_endpoints (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : TriangleSection (fun index => -values (tetrahedron index))) (corner : Fin 3) :
    let key := positiveTriangle tetrahedron cut corner
    key.val.start = tetrahedron corner.succ ∧ key.val.finish = tetrahedron 0 :=
  ofTetrahedron_endpoints tetrahedron corner.succ 0 (cut.tail_negative corner) cut.apex_positive

/-- Negating the values and reversing the edge changes its clock to the complementary clock. -/
private theorem negated_clock (positive negative : Rational) (positiveSign : 0 < positive)
    (negativeSign : negative < 0) :
    -(-positive) / (-negative - -positive) = 1 - (-negative / (positive - negative)) := by
  have gapPositive := Arithmetic.sub_pos_direct (negativeSign.trans positiveSign)
  have gap_eq : -negative - -positive = positive - negative := by ring1
  rewrite [gap_eq, neg_neg]
  apply Fraction.Field.mul_right_cancel_of_ne (c := positive - negative) gapPositive.ne'
  have negativeRead := Fraction.Field.div_mul_cancel_of_ne (-negative) (positive - negative) gapPositive.ne'
  calc
    _ = positive := Fraction.Field.div_mul_cancel_of_ne _ _ gapPositive.ne'
    _ = (positive - negative) - (-negative / (positive - negative)) * (positive - negative) := by
      rewrite [negativeRead]
      ring1
    _ = _ := by ring1

/-- The positive-apex section corner reads its original negative-to-positive ambient key. -/
public theorem positiveTriangle_position (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => -values (tetrahedron index))) (corner : Fin 3) :
    (cut.corner corner).position (fun index => positions (tetrahedron index)) =
      (positiveTriangle tetrahedron cut corner).position positions := by
  apply position_of_weights tetrahedron positions corner.succ 0 (cut.tail_negative corner) cut.apex_positive
  intro index
  dsimp only
  rewrite [cut.corner_weight]
  have clock := negated_clock (values (tetrahedron 0)) (values (tetrahedron corner.succ))
    (cut.apex_positive) (cut.tail_negative corner)
  let time := -(values (tetrahedron corner.succ)) / (values (tetrahedron 0) - values (tetrahedron corner.succ))
  change (if index = 0 then
      1 - (-(-(values (tetrahedron 0))) / (-(values (tetrahedron corner.succ)) - -(values (tetrahedron 0))))
    else 0) +
      (if index = corner.succ then
        -(-(values (tetrahedron 0))) / (-(values (tetrahedron corner.succ)) - -(values (tetrahedron 0))) else 0) =
    (if index = corner.succ then 1 - time else 0) + (if index = 0 then time else 0)
  rewrite [clock]
  change (if index = 0 then 1 - (1 - time) else 0) + (if index = corner.succ then 1 - time else 0) = _
  have twice : (1 : Rational) - (1 - time) = time := by ring1
  rewrite [twice]
  exact add_comm _ _

/-- The original positive-apex key reads the affine ray towards the apex. -/
public theorem positiveTriangle_position_at_clock (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : TriangleSection (fun index => -values (tetrahedron index))) (corner : Fin 3) :
    let key := positiveTriangle tetrahedron cut corner
    key.position positions =
      Vector3.add (Vector3.scale (1 - key.clock) (positions (tetrahedron corner.succ)))
        (Vector3.scale key.clock (positions (tetrahedron 0))) :=
  position_at_tetrahedron_edge tetrahedron positions corner.succ 0 (cut.tail_negative corner) cut.apex_positive

/-- The original ambient edge of a quadrilateral section corner. -/
@[expose] public def quadrilateral (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) (corner : Fin 4) : EdgeRoot values :=
  let edge := Quadrilateral.endpoints corner
  ofTetrahedron tetrahedron edge.1 edge.2 (cut.starting_negative corner) (cut.ending_positive corner)

/-- The quadrilateral section key connects the two original endpoints of its selected crossing. -/
public theorem quadrilateral_endpoints (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) (corner : Fin 4) :
    let edge := Quadrilateral.endpoints corner
    let key := quadrilateral tetrahedron cut corner
    key.val.start = tetrahedron edge.1 ∧ key.val.finish = tetrahedron edge.2 :=
  ofTetrahedron_endpoints tetrahedron _ _ (cut.starting_negative corner) (cut.ending_positive corner)

/-- The quadrilateral section's original corner position reads its ambient edge key. -/
public theorem quadrilateral_position (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) (corner : Fin 4) :
    (cut.corner corner).position (fun index => positions (tetrahedron index)) =
      (quadrilateral tetrahedron cut corner).position positions :=
  position_of_weights tetrahedron positions (Quadrilateral.endpoints corner).1
    (Quadrilateral.endpoints corner).2 (cut.starting_negative corner) (cut.ending_positive corner) _
    (cut.corner_weight corner)

/-- The original quadrilateral key reads its two original endpoint positions at the retained clock. -/
public theorem quadrilateral_position_at_clock (tetrahedron : Fin 4 → Fin ambientCount)
    (positions : Fin ambientCount → Vector3 Rational)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) (corner : Fin 4) :
    let key := quadrilateral tetrahedron cut corner
    let edge := Quadrilateral.endpoints corner
    key.position positions =
      Vector3.add (Vector3.scale (1 - key.clock) (positions (tetrahedron edge.1)))
        (Vector3.scale key.clock (positions (tetrahedron edge.2))) :=
  position_at_tetrahedron_edge tetrahedron positions (Quadrilateral.endpoints corner).1
    (Quadrilateral.endpoints corner).2 (cut.starting_negative corner) (cut.ending_positive corner)

/-- The ordered corner slots for either cyclic orientation of a triangle. -/
@[expose] public def triangleRoute (forward : Bool) : Stokes.OrientedTriangle 3 :=
  if forward then ⟨0, 1, 2⟩ else ⟨0, 2, 1⟩

/-- Read the original triangular section in the chosen cyclic orientation. -/
@[expose] public def triangleFace (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : TriangleSection (fun index => values (tetrahedron index))) (forward : Bool) (corner : Fin 3) :
    EdgeRoot values :=
  triangle tetrahedron cut (SewnPrimitiveFaces.corner (triangleRoute forward) corner)

/-- Read a positive-apex section in the selected cyclic order of its original corners. -/
@[expose] public def positiveTriangleFace (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : TriangleSection (fun index => -values (tetrahedron index))) (forward : Bool) (corner : Fin 3) :
    EdgeRoot values :=
  positiveTriangle tetrahedron cut (SewnPrimitiveFaces.corner (triangleRoute forward) corner)

/-- The three original triangle keys in the chosen cyclic orientation. -/
public theorem triangleFace_keys (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : TriangleSection (fun index => values (tetrahedron index))) (forward : Bool) :
    triangleFace tetrahedron cut forward 0 = triangle tetrahedron cut 0 ∧
      triangleFace tetrahedron cut forward 1 = triangle tetrahedron cut (if forward then 1 else 2) ∧
      triangleFace tetrahedron cut forward 2 = triangle tetrahedron cut (if forward then 2 else 1) := by
  cases forward <;> exact ⟨rfl, rfl, rfl⟩

/-- The chosen cyclic order of the three actual positive-apex keys. -/
public theorem positiveTriangleFace_keys (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : TriangleSection (fun index => -values (tetrahedron index))) (forward : Bool) :
    positiveTriangleFace tetrahedron cut forward 0 = positiveTriangle tetrahedron cut 0 ∧
      positiveTriangleFace tetrahedron cut forward 1 = positiveTriangle tetrahedron cut (if forward then 1 else 2) ∧
      positiveTriangleFace tetrahedron cut forward 2 = positiveTriangle tetrahedron cut (if forward then 2 else 1) := by
  cases forward <;> exact ⟨rfl, rfl, rfl⟩

/-- Read the two quadrilateral triangles in the chosen orientation with one common diagonal. -/
@[expose] public def quadrilateralRoute (forward : Bool) : IndexedQuadrilateral 4 :=
  if forward then ⟨0, 1, 3, 2⟩ else ⟨0, 2, 3, 1⟩

/-- Read the two quadrilateral triangles in the chosen orientation with one common diagonal. -/
@[expose] public def quadrilateralFaces (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) (forward : Bool)
    (face : Fin 2) (corner : Fin 3) : EdgeRoot values :=
  quadrilateral tetrahedron cut (SewnPrimitiveFaces.corner ((quadrilateralRoute forward).faces face) corner)

/-- The three original keys in the first oriented diagonal triangle. -/
public theorem quadrilateralFaces_first (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) (forward : Bool) :
    quadrilateralFaces tetrahedron cut forward 0 0 = quadrilateral tetrahedron cut 0 ∧
      quadrilateralFaces tetrahedron cut forward 0 1 = quadrilateral tetrahedron cut (if forward then 1 else 2) ∧
      quadrilateralFaces tetrahedron cut forward 0 2 = quadrilateral tetrahedron cut 3 := by
  unfold quadrilateralFaces
  rewrite [IndexedQuadrilateral.faces_zero]
  cases forward <;> exact ⟨rfl, rfl, rfl⟩

/-- The three original keys in the second oriented diagonal triangle. -/
public theorem quadrilateralFaces_second (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) (forward : Bool) :
    quadrilateralFaces tetrahedron cut forward 1 0 = quadrilateral tetrahedron cut 0 ∧
      quadrilateralFaces tetrahedron cut forward 1 1 = quadrilateral tetrahedron cut 3 ∧
      quadrilateralFaces tetrahedron cut forward 1 2 = quadrilateral tetrahedron cut (if forward then 2 else 1) := by
  unfold quadrilateralFaces
  rewrite [IndexedQuadrilateral.faces_one]
  cases forward <;> exact ⟨rfl, rfl, rfl⟩

end Purelib.Geometry.Surfaces.Implicit.EdgeRoot
