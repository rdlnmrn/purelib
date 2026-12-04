module

public import Purelib.Geometry.Space.Polytope.Diagonal
-- Read the original checked facet's boundary traversal at its four literal positions.
import Purelib.Geometry.Space.Polytope.Boundary
import Purelib.Data.List.Nodup
public import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-! # Strict affine crossings of two actual spatial diagonals -/

namespace Purelib.Geometry.Space.Polytope

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval

/-- The strict zero cut uses the original segment's affine normalization. -/
private theorem zeroParameter (low high : Rational) (lo : low < 0) (hi : 0 < high) :
    let time := ConvexCombination.segmentParameter low high 0
    0 < time ∧ time < 1 ∧ time * (high - low) = -low := by
  dsimp only
  have ascending := lo.trans hi
  have positive := Arithmetic.sub_pos_direct ascending
  rewrite [ConvexCombination.segmentParameter, ite_eq_left ascending.le]
  refine ⟨Field.div_pos_direct (Arithmetic.sub_pos_direct lo) positive, ?_, ?_⟩
  · apply (Field.div_lt_iff_pos positive).mpr
    have difference := Arithmetic.sub_lt_sub_right_direct hi low
    exact difference.trans_eq (by ring0)
  · exact (Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne').trans (by ring0)

/-- The signed value of an original point relative to a directed line in a spatial facet. -/
@[expose] public def signed (normal a b p : Vector3 Rational) : Rational :=
  Vector3.dot normal (Vector3.cross (Vector3.displacement a b) (Vector3.displacement a p))

/-- The signed coordinate determinants solve the spatial displacement equation in the facet plane. -/
private theorem displacement_solution (normal u v w : Vector3 Rational)
    (inPlaneU : Vector3.dot normal u = 0) (inPlaneV : Vector3.dot normal v = 0)
    (inPlaneW : Vector3.dot normal w = 0) :
    Vector3.scale (Vector3.dot normal (Vector3.cross u v)) w =
      Vector3.add (Vector3.scale (Vector3.dot normal (Vector3.cross w v)) u)
        (Vector3.scale (-(Vector3.dot normal (Vector3.cross w u))) v) := by
  let signed := fun x y : Vector3 Rational => Vector3.dot normal (Vector3.cross x y)
  have identity : Vector3.scale (signed u v) w =
      Vector3.add (Vector3.add (Vector3.scale (signed w v) u)
          (Vector3.scale (-signed w u) v))
        (Vector3.add
          (Vector3.add (Vector3.scale (Vector3.dot normal w) (Vector3.cross u v))
            (Vector3.scale (-(Vector3.dot normal u)) (Vector3.cross w v)))
          (Vector3.scale (Vector3.dot normal v) (Vector3.cross w u))) := by
    apply Vector3.ext <;> unfold signed Vector3.scale Vector3.dot Vector3.cross Vector3.add <;> ring0
  rewrite [inPlaneW, inPlaneU, inPlaneV] at identity
  apply Eq.trans identity
  apply Vector3.ext <;> unfold signed Vector3.scale Vector3.add <;>
    rewrite [show -(0 : Rational) = 0 by ring0] <;> ring0

/-- A pair of strictly crossing coplanar directed spatial segments has equal physical interpolations. -/
private theorem crossing_read (normal a b c d : Vector3 Rational)
    (planeB : Vector3.dot normal (Vector3.displacement a b) = 0)
    (planeC : Vector3.dot normal (Vector3.displacement a c) = 0)
    (planeD : Vector3.dot normal (Vector3.displacement a d) = 0)
    (low : -(signed normal b d a) < 0) (high : 0 < -(signed normal b d c))
    (first second : Rational)
    (firstRead : first * (-(signed normal b d c) - -(signed normal b d a)) = -(-(signed normal b d a)))
    (secondRead : second * (signed normal a c d - signed normal a c b) = -(signed normal a c b)) :
    Vector3.add a (Vector3.scale first (Vector3.displacement a c)) =
      Vector3.add b (Vector3.scale second (Vector3.displacement b d)) := by
  let u := Vector3.displacement a c
  let v := Vector3.displacement b d
  let w := Vector3.displacement a b
  let delta := Vector3.dot normal (Vector3.cross u v)
  have inPlaneV : Vector3.dot normal v = 0 := by
    have same : Vector3.dot normal v = Vector3.dot normal (Vector3.displacement a d) -
        Vector3.dot normal (Vector3.displacement a b) := by
      unfold v Vector3.dot Vector3.displacement
      ring0
    rewrite [same, planeD, planeB]
    ring0
  have firstDifference : -(signed normal b d c) - -(signed normal b d a) = delta := by
    unfold delta signed u v Vector3.dot Vector3.displacement Vector3.cross
    ring0
  have secondDifference : signed normal a c d - signed normal a c b = delta := by
    unfold delta signed u v Vector3.dot Vector3.displacement Vector3.cross
    ring0
  have positive : 0 < delta := firstDifference ▸ Arithmetic.sub_pos_direct (low.trans high)
  have firstNumerator : first * delta = Vector3.dot normal (Vector3.cross w v) := by
    rewrite [← firstDifference, firstRead]
    unfold signed w v Vector3.dot Vector3.displacement Vector3.cross
    ring0
  have secondNumerator : second * delta = Vector3.dot normal (Vector3.cross w u) := by
    rewrite [← secondDifference, secondRead]
    unfold signed w u Vector3.dot Vector3.displacement Vector3.cross
    ring0
  have scaled := displacement_solution normal u v w planeC inPlaneV planeB
  change Vector3.scale delta w =
      Vector3.add (Vector3.scale _ u) (Vector3.scale (-_) v) at scaled
  rewrite [← firstNumerator, ← secondNumerator] at scaled
  have component (projection : Vector3 Rational → Rational)
      (add : ∀ p q, projection (Vector3.add p q) = projection p + projection q)
      (scale : ∀ time p, projection (Vector3.scale time p) = time * projection p)
      (displacement : ∀ p q, projection (Vector3.displacement p q) = projection q - projection p) :
      projection (Vector3.add a (Vector3.scale first u)) =
        projection (Vector3.add b (Vector3.scale second v)) := by
    have read := congrArg projection scaled
    rewrite [scale, add, scale, scale, displacement] at read
    rewrite [add, add, scale, scale]
    apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne positive.ne'
    calc
      (projection a + first * projection u) * delta =
          delta * projection a + (first * delta) * projection u := by ring0
      _ = delta * projection a + (delta * (projection b - projection a) +
          (second * delta) * projection v) := by
        rewrite [read]
        ring0
      _ = (projection b + second * projection v) * delta := by ring0
  apply Vector3.ext
  · exact component Vector3.t (by intros; rfl) (by intros; rfl) (by intros; rfl)
  · exact component Vector3.r (by intros; rfl) (by intros; rfl) (by intros; rfl)
  · exact component Vector3.s (by intros; rfl) (by intros; rfl) (by intros; rfl)

namespace Facet

/-- The two affine diagonal crossing fractions computed from the four spatial facet vertices. -/
@[expose] public def diagonalFractions {vertexCount : Nat}
    (positions : VectorData (Vector3 Rational) vertexCount)
    (facet : Facet vertexCount) (fourth : Fin vertexCount) : Rational × Rational :=
  let a := positions facet.third
  let b := positions fourth
  let c := positions facet.anchor
  let d := positions facet.next
  let normal := facet.normal
  (ConvexCombination.segmentParameter (-(signed normal b d a)) (-(signed normal b d c)) 0,
    ConvexCombination.segmentParameter (signed normal a c b) (signed normal a c d) 0)

/-- The computed diagonal crossing fractions are strictly interior and yield the same spatial point. -/
public theorem diagonalSegments_spec {vertexCount sourceCount targetCount : Nat}
    {positions : VectorData (Vector3 Rational) vertexCount} {interior : Vector3 Rational}
    {source : Stokes.Triangulation vertexCount sourceCount}
    {target : Stokes.Triangulation vertexCount targetCount}
    (facet : Facet vertexCount) (valid : facet.Valid positions interior)
    (fourth : Fin vertexCount) (quadrilateral : facet.tail = [fourth])
    (sourceChart : Spatial.Charts source positions) (targetChart : Spatial.Charts target positions)
    (left : Corner source) (right : Corner target)
    (leftEdge : left.edge = ⟨facet.third, facet.anchor⟩)
    (rightEdge : right.edge = ⟨fourth, facet.next⟩) :
    let fractions := diagonalFractions positions facet fourth
    0 < fractions.1 ∧ fractions.1 < 1 ∧ 0 < fractions.2 ∧ fractions.2 < 1 ∧
      ∀ (h1 : 0 < fractions.1) (h2 : fractions.1 < 1) (h3 : 0 < fractions.2) (h4 : fractions.2 < 1),
        let leftRequest := Point.SegmentPoint.ofFraction
          ((Spatial.inputs sourceChart left.face).points left.position)
          ((Spatial.inputs sourceChart left.face).points left.next.position) fractions.1 h1 h2
        let rightRequest := Point.SegmentPoint.ofFraction
          ((Spatial.inputs targetChart right.face).points right.position)
          ((Spatial.inputs targetChart right.face).points right.next.position) fractions.2 h3 h4
        trianglePoint positions (source.faces left.face) leftRequest.point.x leftRequest.point.y =
          trianglePoint positions (target.faces right.face) rightRequest.point.x rightRequest.point.y := by
  let vertices := [facet.anchor, facet.next, facet.third, fourth]
  have vertexWord : facet.vertices = vertices := by
    unfold Facet.vertices
    rewrite [quadrilateral]
    rfl
  have edges : facet.edges = [⟨facet.anchor, facet.next⟩, ⟨facet.next, facet.third⟩,
      ⟨facet.third, fourth⟩, ⟨fourth, facet.anchor⟩] := by
    unfold Facet.edges
    rewrite [quadrilateral]
    rfl
  have distinct (i j : Fin 4) (different : i ≠ j) :
      vertices[i.val]'i.isLt ≠ vertices[j.val]'j.isLt := by
    have nodup : vertices.Nodup := vertexWord ▸ valid.2.2.2.1
    intro equal
    exact different (Fin.ext (Purelib.Data.List.Nodup.getElem_index_injective nodup i.isLt j.isLt equal))
  have member (i : Fin 4) : vertices[i.val]'i.isLt ∈ facet.vertices :=
    vertexWord.symm ▸ List.getElem_mem i.isLt
  have facePlane (i j : Fin 4) :
      Vector3.dot facet.normal (Vector3.displacement
        (positions (vertices[i.val]'i.isLt)) (positions (vertices[j.val]'j.isLt))) = 0 := by
    calc
      _ = facet.planeValue positions (positions (vertices[j.val]'j.isLt)) -
          facet.planeValue positions (positions (vertices[i.val]'i.isLt)) := by
        unfold Facet.planeValue Vector3.dot Vector3.displacement
        ring0
      _ = 0 := by
        rewrite [valid.1 _ (member j), valid.1 _ (member i)]
        ring0
  have edge23 : (⟨facet.third, fourth⟩ : Stokes.OrientedEdge vertexCount) ∈ facet.edges :=
    edges.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have edge30 : (⟨fourth, facet.anchor⟩ : Stokes.OrientedEdge vertexCount) ∈ facet.edges :=
    edges.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have edge01 : (⟨facet.anchor, facet.next⟩ : Stokes.OrientedEdge vertexCount) ∈ facet.edges :=
    edges.symm ▸ List.Mem.head _
  let a := positions facet.third
  let b := positions fourth
  let c := positions facet.anchor
  let d := positions facet.next
  let normal := facet.normal
  have abd : 0 < signed normal a b d :=
    valid.2.2.2.2.1 _ edge23 _ (member 1) (distinct 1 2 (by decide)) (distinct 1 3 (by decide))
  have abc : 0 < signed normal a b c :=
    valid.2.2.2.2.1 _ edge23 _ (member 0) (distinct 0 2 (by decide)) (distinct 0 3 (by decide))
  have bcd : 0 < signed normal b c d :=
    valid.2.2.2.2.1 _ edge30 _ (member 1) (distinct 1 3 (by decide)) (distinct 1 0 (by decide))
  have cda : 0 < signed normal c d a :=
    valid.2.2.2.2.1 _ edge01 _ (member 2) (distinct 2 0 (by decide)) (distinct 2 1 (by decide))
  have firstLow : -(signed normal b d a) < 0 := by
    have lower := Arithmetic.neg_lt_neg_direct abd
    change -(signed normal a b d) < 0 at lower
    have same : -(signed normal b d a) = -(signed normal a b d) := by
      unfold signed Vector3.dot Vector3.cross Vector3.displacement
      ring0
    rewrite [same]
    exact lower
  have firstHigh : 0 < -(signed normal b d c) := bcd.trans_eq (by
    unfold signed Vector3.dot Vector3.cross Vector3.displacement
    ring0)
  have secondLow : signed normal a c b < 0 := by
    have lower := Arithmetic.neg_lt_neg_direct abc
    change -(signed normal a b c) < 0 at lower
    have same : signed normal a c b = -(signed normal a b c) := by
      unfold signed Vector3.dot Vector3.cross Vector3.displacement
      ring0
    rewrite [same]
    exact lower
  have secondHigh : 0 < signed normal a c d := cda.trans_eq (by
    unfold signed Vector3.dot Vector3.cross Vector3.displacement
    ring0)
  let firstTime := ConvexCombination.segmentParameter (-(signed normal b d a)) (-(signed normal b d c)) 0
  let secondTime := ConvexCombination.segmentParameter (signed normal a c b) (signed normal a c d) 0
  have first := zeroParameter _ _ firstLow firstHigh
  have second := zeroParameter _ _ secondLow secondHigh
  have same := crossing_read normal a b c d (facePlane 2 3) (facePlane 2 0) (facePlane 2 1)
    firstLow firstHigh firstTime secondTime first.2.2 second.2.2
  refine ⟨first.1, first.2.1, second.1, second.2.1, fun h1 h2 h3 h4 => ?_⟩
  let leftRequest := Point.SegmentPoint.ofFraction
    ((Spatial.inputs sourceChart left.face).points left.position)
    ((Spatial.inputs sourceChart left.face).points left.next.position) firstTime h1 h2
  let rightRequest := Point.SegmentPoint.ofFraction
    ((Spatial.inputs targetChart right.face).points right.position)
    ((Spatial.inputs targetChart right.face).points right.next.position) secondTime h3 h4
  have leftStart : left.vertex = facet.third := congrArg Stokes.OrientedEdge.start leftEdge
  have leftFinish : left.next.vertex = facet.anchor := congrArg Stokes.OrientedEdge.finish leftEdge
  have rightStart : right.vertex = fourth := congrArg Stokes.OrientedEdge.start rightEdge
  have rightFinish : right.next.vertex = facet.next := congrArg Stokes.OrientedEdge.finish rightEdge
  change trianglePoint positions (source.faces left.face) leftRequest.point.x leftRequest.point.y =
    trianglePoint positions (target.faces right.face) rightRequest.point.x rightRequest.point.y
  rewrite [trianglePoint_segment sourceChart left leftRequest, trianglePoint_segment targetChart right rightRequest]
  unfold Spatial.edge
  change Vector3.add (positions left.vertex)
      (Vector3.scale firstTime (Vector3.displacement (positions left.vertex) (positions left.next.vertex))) =
    Vector3.add (positions right.vertex)
      (Vector3.scale secondTime (Vector3.displacement (positions right.vertex) (positions right.next.vertex)))
  rewrite [leftStart, leftFinish, rightStart, rightFinish]
  exact same

/-- Compute the two actual interior diagonal requests of a checked strictly convex quadrilateral.

The source diagonal is directed from the third displayed boundary vertex to
the anchor. The target is directed from the fourth vertex to the second.
The original facet's supporting tests supply the strict clipping signs.
Both returned chart requests read the same exact spatial point.
-/
@[expose] public def diagonalSegments {vertexCount sourceCount targetCount : Nat}
    {positions : VectorData (Vector3 Rational) vertexCount} {interior : Vector3 Rational}
    {source : Stokes.Triangulation vertexCount sourceCount}
    {target : Stokes.Triangulation vertexCount targetCount}
    (facet : Facet vertexCount) (valid : facet.Valid positions interior)
    (fourth : Fin vertexCount) (quadrilateral : facet.tail = [fourth])
    (sourceChart : Spatial.Charts source positions) (targetChart : Spatial.Charts target positions)
    (left : Corner source) (right : Corner target)
    (leftEdge : left.edge = ⟨facet.third, facet.anchor⟩)
    (rightEdge : right.edge = ⟨fourth, facet.next⟩) :
    { split :
        Point.SegmentPoint ((Spatial.inputs sourceChart left.face).points left.position)
          ((Spatial.inputs sourceChart left.face).points left.next.position) ×
        Point.SegmentPoint ((Spatial.inputs targetChart right.face).points right.position)
          ((Spatial.inputs targetChart right.face).points right.next.position) //
      trianglePoint positions (source.faces left.face) split.1.point.x split.1.point.y =
        trianglePoint positions (target.faces right.face) split.2.point.x split.2.point.y } :=
  let fractions := diagonalFractions positions facet fourth
  let spec := diagonalSegments_spec facet valid fourth quadrilateral sourceChart targetChart left right leftEdge
    rightEdge
  let leftRequest := Point.SegmentPoint.ofFraction
    ((Spatial.inputs sourceChart left.face).points left.position)
    ((Spatial.inputs sourceChart left.face).points left.next.position) fractions.1 spec.1 spec.2.1
  let rightRequest := Point.SegmentPoint.ofFraction
    ((Spatial.inputs targetChart right.face).points right.position)
    ((Spatial.inputs targetChart right.face).points right.next.position) fractions.2 spec.2.2.1 spec.2.2.2.1
  ⟨(leftRequest, rightRequest), spec.2.2.2.2 spec.1 spec.2.1 spec.2.2.1 spec.2.2.2.1⟩

end Facet

end Purelib.Geometry.Space.Polytope
