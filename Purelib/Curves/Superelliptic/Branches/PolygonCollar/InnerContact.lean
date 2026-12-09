module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Geometry.Rational.Triangulation.Boundary
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Fin.Cyclic.Reversal
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Tactic.Ring

/-!
# Contacts with the same retained inner collar boundary

Every forward inner side is an exposed side of the original collar mesh.
Its contacts with the retained faces stay on their indexed corners and
edges, including the exact anchored reversal used by the inner filling.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

namespace Collar

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Geometry.Rational.Polygon

/-- Every actual one-one inner side is retained and has no opposite original face occurrence. -/
private theorem inner_edge_exposed (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length) :
    let edge := (collar.mesh.faces (Code.encode index (1 : Fin 2))).edge 1
    edge ∈ collar.mesh.boundary ∧ edge.reverse ∉ Stokes.triangleEdgeOccurrences collar.mesh.faces := by
  refine ⟨(boundary_mem_iff polygon collar _).mpr ⟨index, .inr rfl⟩, ?_⟩
  have enough : 3 ≤ polygon.joinedReadings.length :=
    Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four
  have original := Stokes.triangleEdgeOccurrences_congr collar.faces_eq
  intro reversed
  rewrite [original, collar.faces_eq] at reversed
  exact ((IndexedQuadrilaterals.cyclicFace_reverse_mem_iff polygon.joinedReadings_pos enough
    (Code.encode index (1 : Fin 2)) 1).mp reversed)
      (.inr ⟨congrArg Fin.val (IndexedQuadrilaterals.sideIndex_encode index 1), rfl⟩)

/-- The same actual exposed side reads its retained forward inner point at every rational parameter. -/
private theorem inner_edge_point (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (index : Fin polygon.joinedReadings.length)
    (time : Fraction.Rational) :
    let edge := (collar.mesh.faces (Code.encode index (1 : Fin 2))).edge 1
    line (vertex polygon collar edge.start) (vertex polygon collar edge.finish - vertex polygon collar edge.start)
      time = innerPoint polygon collar index time := by
  dsimp only
  rewrite [IndexedQuadrilaterals.cyclic_inner_edge polygon.joinedReadings_pos collar.mesh collar.faces_eq,
    vertex_inner, vertex_inner]
  exact (inner_point_eq polygon collar index time).symm

/-- Every forward inner boundary point avoids every strict point of the original retained collar faces. -/
theorem inner_point_avoids_strict (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (separated : NonneighborDisjoint polygon collar)
    (index : Fin polygon.joinedReadings.length) (face : Fin (2 * polygon.joinedReadings.length))
    (query : Canonical)
    (strict :
      0 < Triangle.determinant (vertex polygon collar (collar.mesh.faces face).first)
        (vertex polygon collar (collar.mesh.faces face).second) query ∧
      0 < Triangle.determinant (vertex polygon collar (collar.mesh.faces face).second)
        (vertex polygon collar (collar.mesh.faces face).third) query ∧
      0 < Triangle.determinant (vertex polygon collar (collar.mesh.faces face).third)
        (vertex polygon collar (collar.mesh.faces face).first) query)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    innerPoint polygon collar index time ≠ query := by
  have exposed := inner_edge_exposed polygon collar index
  have disjoint := Triangulation.FaceIntersections.boundary_avoids_strict
    (vertex polygon collar) collar.mesh (faceArea_positive polygon collar)
    (face_intersections polygon collar separated)
    ((collar.mesh.faces (Code.encode index (1 : Fin 2))).edge 1) exposed.1 exposed.2
    face query strict time unit
  intro same
  exact disjoint ((inner_edge_point polygon collar index time).trans same)

/-- An original anchored inner-word point reads its same forward inner edge at the complementary parameter.

The original word equality and stored count preserve both bounded
positions. Anchored reversal supplies the exact original edge index,
without searching for coincident endpoint values or constructing a word.
-/
theorem inner_word_point_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar) (edge : Fin (collar.count - 3 + 3))
    (time : Fraction.Rational) :
    let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
    let original := Fin.cast collar.count_eq (Reversal.index positive
      (Successor.cyclicSuccessor positive (Fin.cast (innerWord_count polygon collar) edge)))
    Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (values index)) edge time =
        innerPoint polygon collar original (1 - time) := by
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let rootPositive := Nat.zero_lt_succ (collar.count - 3 + 2)
  let coordinates : Fin collar.count → Canonical := fun index => collar.inner (Fin.cast collar.count_eq index)
  let reversed := fun index : Fin collar.count => coordinates (Reversal.index positive index)
  let original := Reversal.index positive
    (Successor.cyclicSuccessor positive (Fin.cast (innerWord_count polygon collar) edge))
  have castPoint {sourceCount targetCount : Nat} (same : sourceCount = targetCount)
      (sourcePositive : 0 < sourceCount) (targetPositive : 0 < targetCount)
      (read : Fin targetCount → Canonical) (index : Fin sourceCount) (parameter : Fraction.Rational) :
      Boundary.point sourcePositive (fun position => read (Fin.cast same position)) index parameter =
        Boundary.point targetPositive read (Fin.cast same index) parameter := by
    cases same
    rfl
  have wordPoint := congrArg
    (fun word : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3) =>
      Boundary.point rootPositive (fun index => collar.inner (word index)) edge time) word_eq
  have reversedPoint : Boundary.point rootPositive
      (fun index => collar.inner (innerWord polygon collar index)) edge time =
        Boundary.point rootPositive
          (fun index => reversed (Fin.cast (innerWord_count polygon collar) index)) edge time := by
    unfold Boundary.point
    dsimp only
    rewrite [innerWord_apply, innerWord_apply]
    rfl
  calc
    Boundary.point rootPositive (fun index => collar.inner (values index)) edge time =
        Boundary.point rootPositive
          (fun index => reversed (Fin.cast (innerWord_count polygon collar) index)) edge time :=
      wordPoint.trans reversedPoint
    _ = Boundary.point positive reversed (Fin.cast (innerWord_count polygon collar) edge) time :=
      castPoint (innerWord_count polygon collar) rootPositive positive reversed edge time
    _ = Boundary.point positive coordinates original (1 - time) :=
      Boundary.point_reversed positive coordinates _ time
    _ = Boundary.point polygon.joinedReadings_pos (fun index => collar.inner index)
        (Fin.cast collar.count_eq original) (1 - time) :=
      castPoint collar.count_eq positive polygon.joinedReadings_pos (fun index => collar.inner index)
        original (1 - time)
    _ = innerPoint polygon collar (Fin.cast collar.count_eq original) (1 - time) :=
      (inner_point_eq polygon collar _ _).symm

/-- Every edge of the same anchored opposite inner word avoids strict original collar-face points. -/
theorem inner_word_point_avoids_strict (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (separated : NonneighborDisjoint polygon collar)
    (values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3))
    (word_eq : values = innerWord polygon collar)
    (face : Fin (2 * polygon.joinedReadings.length)) (query : Canonical)
    (strict :
      0 < Triangle.determinant (vertex polygon collar (collar.mesh.faces face).first)
        (vertex polygon collar (collar.mesh.faces face).second) query ∧
      0 < Triangle.determinant (vertex polygon collar (collar.mesh.faces face).second)
        (vertex polygon collar (collar.mesh.faces face).third) query ∧
      0 < Triangle.determinant (vertex polygon collar (collar.mesh.faces face).third)
        (vertex polygon collar (collar.mesh.faces face).first) query)
    (edge : Fin (collar.count - 3 + 3)) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    Boundary.point (Nat.zero_lt_succ (collar.count - 3 + 2))
      (fun index => collar.inner (values index)) edge time ≠ query := by
  have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  intro same
  exact inner_point_avoids_strict polygon collar separated _ face query strict (1 - time) complement
    ((inner_word_point_eq polygon collar values word_eq edge time).symm.trans same)

/-- An original inner-layer label is distinct from every original outer-layer label. -/
private theorem inner_ne_outer {count : Nat} (inner outer : Fin count) :
    IndexedQuadrilaterals.innerIndex inner ≠ IndexedQuadrilaterals.outerIndex outer := by
  intro same
  have scalar := congrArg Fin.val same
  change count + inner.val = outer.val at scalar
  exact (Nat.not_lt_of_ge ((Nat.le_add_right count inner.val).trans_eq scalar)) outer.isLt

/-- An inner label in a retained first face is its single original inner corner. -/
private theorem inner_corner_first (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (faceEdge inner : Fin polygon.joinedReadings.length)
    (corner : CornerWalks.OrientedTriangle.ContainsVertex
      (collar.mesh.faces (Code.encode faceEdge (0 : Fin 2))) (IndexedQuadrilaterals.innerIndex inner)) :
    IndexedQuadrilaterals.innerIndex inner = IndexedQuadrilaterals.innerIndex faceEdge := by
  rewrite [collar.faces_eq _, IndexedQuadrilaterals.cyclicFace_encode] at corner
  change IndexedQuadrilaterals.innerIndex inner =
      IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos faceEdge) ∨
    IndexedQuadrilaterals.innerIndex inner = IndexedQuadrilaterals.outerIndex faceEdge ∨
    IndexedQuadrilaterals.innerIndex inner = IndexedQuadrilaterals.innerIndex faceEdge at corner
  rcases corner with first | second | last
  · exact (inner_ne_outer inner _ first).elim
  · exact (inner_ne_outer inner _ second).elim
  · exact last

/-- An inner label in a retained second face is one of that face's two original inner corners. -/
private theorem inner_corner_second (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (faceEdge inner : Fin polygon.joinedReadings.length)
    (corner : CornerWalks.OrientedTriangle.ContainsVertex
      (collar.mesh.faces (Code.encode faceEdge (1 : Fin 2))) (IndexedQuadrilaterals.innerIndex inner)) :
    IndexedQuadrilaterals.innerIndex inner = IndexedQuadrilaterals.innerIndex faceEdge ∨
      IndexedQuadrilaterals.innerIndex inner =
        IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos faceEdge) := by
  rewrite [collar.faces_eq _, IndexedQuadrilaterals.cyclicFace_encode] at corner
  change IndexedQuadrilaterals.innerIndex inner =
      IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos faceEdge) ∨
    IndexedQuadrilaterals.innerIndex inner = IndexedQuadrilaterals.innerIndex faceEdge ∨
    IndexedQuadrilaterals.innerIndex inner =
      IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos faceEdge) at corner
  rcases corner with first | second | last
  · exact (inner_ne_outer inner _ first).elim
  · exact .inl second
  · exact .inr last

/-- No all-inner original edge is a side of a retained first collar face. -/
private theorem inner_edge_first_absent (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (faceEdge inner : Fin polygon.joinedReadings.length) :
    (⟨IndexedQuadrilaterals.innerIndex inner,
      IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos inner)⟩ :
        Stokes.OrientedEdge (2 * polygon.joinedReadings.length)) ∉
      (collar.mesh.faces (Code.encode faceEdge (0 : Fin 2))).boundary := by
  intro member
  rewrite [collar.faces_eq _, IndexedQuadrilaterals.cyclicFace_encode] at member
  rcases Membership.mem_cons.mp member with same | remaining
  · exact inner_ne_outer inner _ (congrArg Stokes.OrientedEdge.start same)
  · rcases Membership.mem_cons.mp remaining with same | remaining
    · exact inner_ne_outer inner _ (congrArg Stokes.OrientedEdge.start same)
    · have same := Membership.mem_singleton.mp remaining
      exact inner_ne_outer _ _ (congrArg Stokes.OrientedEdge.finish same)

/-- An all-inner original edge in a retained second collar face is that face's exact inner side. -/
private theorem inner_edge_second_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (faceEdge inner : Fin polygon.joinedReadings.length)
    (member : (⟨IndexedQuadrilaterals.innerIndex inner,
      IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos inner)⟩ :
        Stokes.OrientedEdge (2 * polygon.joinedReadings.length)) ∈
      (collar.mesh.faces (Code.encode faceEdge (1 : Fin 2))).boundary) :
    (⟨IndexedQuadrilaterals.innerIndex inner,
      IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos inner)⟩ :
        Stokes.OrientedEdge (2 * polygon.joinedReadings.length)) =
      ⟨IndexedQuadrilaterals.innerIndex faceEdge,
        IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos faceEdge)⟩ := by
  rewrite [collar.faces_eq _, IndexedQuadrilaterals.cyclicFace_encode] at member
  rcases Membership.mem_cons.mp member with same | remaining
  · exact (inner_ne_outer inner _ (congrArg Stokes.OrientedEdge.start same)).elim
  · rcases Membership.mem_cons.mp remaining with same | remaining
    · exact same
    · have same := Membership.mem_singleton.mp remaining
      exact (inner_ne_outer _ _ (congrArg Stokes.OrientedEdge.finish same)).elim

/-- A retained forward inner point in a collar face meets its indexed inner endpoint or actual inner side. -/
private theorem inner_point_contact (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (separated : NonneighborDisjoint polygon collar)
    (index : Fin polygon.joinedReadings.length) (face : Fin (2 * polygon.joinedReadings.length))
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (member : FaceContains polygon collar face (innerPoint polygon collar index time)) :
    (∃ corner : Fin (2 * polygon.joinedReadings.length),
      (corner = IndexedQuadrilaterals.innerIndex index ∨ corner =
        IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos index)) ∧
      CornerWalks.OrientedTriangle.ContainsVertex (collar.mesh.faces face) corner ∧
      vertex polygon collar corner = innerPoint polygon collar index time) ∨
    (⟨IndexedQuadrilaterals.innerIndex index,
      IndexedQuadrilaterals.innerIndex (Successor.cyclicSuccessor polygon.joinedReadings_pos index)⟩ :
        Stokes.OrientedEdge (2 * polygon.joinedReadings.length)) ∈ (collar.mesh.faces face).boundary := by
  let edge := (collar.mesh.faces (Code.encode index (1 : Fin 2))).edge 1
  have exposed := inner_edge_exposed polygon collar index
  have contact := Triangulation.FaceIntersections.boundary_contact
    (vertex polygon collar) collar.mesh (faceArea_positive polygon collar)
    (face_intersections polygon collar separated) edge exposed.1 exposed.2
    face (innerPoint polygon collar index time) time unit (inner_edge_point polygon collar index time) member
  have reading := IndexedQuadrilaterals.cyclic_inner_edge polygon.joinedReadings_pos
    collar.mesh collar.faces_eq index
  rcases contact with ⟨corner, endpoint, atFace, same⟩ | atFace
  · exact .inl ⟨corner, Eq.mp (congrArg
      (fun original : Stokes.OrientedEdge (2 * polygon.joinedReadings.length) =>
        corner = original.start ∨ corner = original.finish) reading) endpoint, atFace, same⟩
  · exact .inr (Eq.mp (congrArg (fun original => original ∈ (collar.mesh.faces face).boundary) reading) atFace)

/-- An inner boundary point in an original first collar face is its same single retained inner corner. -/
theorem inner_point_first_face (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (separated : NonneighborDisjoint polygon collar)
    (faceEdge innerEdge : Fin polygon.joinedReadings.length) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (member : FaceContains polygon collar (Code.encode faceEdge (0 : Fin 2))
      (innerPoint polygon collar innerEdge time)) :
    innerPoint polygon collar innerEdge time = collar.inner faceEdge := by
  rcases inner_point_contact polygon collar separated innerEdge (Code.encode faceEdge (0 : Fin 2))
      time unit member with ⟨corner, endpoint, atFace, same⟩ | atFace
  · rcases endpoint with rfl | rfl
    all_goals
      have label := inner_corner_first polygon collar faceEdge _ atFace
      exact same.symm.trans ((congrArg (vertex polygon collar) label).trans (vertex_inner polygon collar faceEdge))
  · exact (inner_edge_first_absent polygon collar faceEdge innerEdge atFace).elim

/-- An inner boundary point in an original second collar face lies on that face's same retained inner side. -/
theorem inner_point_second_face (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (separated : NonneighborDisjoint polygon collar)
    (faceEdge innerEdge : Fin polygon.joinedReadings.length) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (member : FaceContains polygon collar (Code.encode faceEdge (1 : Fin 2))
      (innerPoint polygon collar innerEdge time)) :
    ∃ parameter : Fraction.Rational, (0 ≤ parameter ∧ parameter ≤ 1) ∧
      innerPoint polygon collar faceEdge parameter = innerPoint polygon collar innerEdge time := by
  have atCorner (inner : Fin polygon.joinedReadings.length)
      (corner : CornerWalks.OrientedTriangle.ContainsVertex
        (collar.mesh.faces (Code.encode faceEdge (1 : Fin 2))) (IndexedQuadrilaterals.innerIndex inner))
      (same : vertex polygon collar (IndexedQuadrilaterals.innerIndex inner) =
        innerPoint polygon collar innerEdge time) :
      ∃ parameter : Fraction.Rational, (0 ≤ parameter ∧ parameter ≤ 1) ∧
        innerPoint polygon collar faceEdge parameter = innerPoint polygon collar innerEdge time := by
    rcases inner_corner_second polygon collar faceEdge inner corner with atStart | atFinish
    · have coordinate := (vertex_inner polygon collar faceEdge).symm.trans
        ((congrArg (vertex polygon collar) atStart.symm).trans same)
      exact ⟨0, by decide, (inner_point_eq polygon collar faceEdge 0).trans
        ((line_zero _ _).trans coordinate)⟩
    · have coordinate := (vertex_inner polygon collar
        (Successor.cyclicSuccessor polygon.joinedReadings_pos faceEdge)).symm.trans
          ((congrArg (vertex polygon collar) atFinish.symm).trans same)
      exact ⟨1, by decide, (inner_point_eq polygon collar faceEdge 1).trans
        ((line_one _ _).trans coordinate)⟩
  rcases inner_point_contact polygon collar separated innerEdge (Code.encode faceEdge (1 : Fin 2))
      time unit member with ⟨corner, endpoint, atFace, same⟩ | atFace
  · rcases endpoint with rfl | rfl
    · exact atCorner innerEdge atFace same
    · exact atCorner (Successor.cyclicSuccessor polygon.joinedReadings_pos innerEdge) atFace same
  · have endpoints := congrArg Stokes.OrientedEdge.start
      (inner_edge_second_eq polygon collar faceEdge innerEdge atFace)
    have indexEq : innerEdge = faceEdge := Fin.ext (Nat.add_left_cancel (congrArg Fin.val endpoints))
    exact ⟨time, unit, congrArg (fun index => innerPoint polygon collar index time) indexEq.symm⟩

end Collar

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
