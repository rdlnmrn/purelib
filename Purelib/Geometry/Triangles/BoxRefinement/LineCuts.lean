module

public import Purelib.Geometry.Triangles.Containment.Decision
public import Purelib.Geometry.Triangles.InteriorPoint
public import Purelib.Geometry.Triangles.AffineCut
-- The corner search retains the existing finite-avoidance sample and caches.
public import Purelib.Geometry.Projective.Hermitian.Box.Sample
-- The original box-side coordinates require the affine-cut reading body.
-- The local source-index correspondence reduces the original triangle-cut source tables.
import Purelib.Topology.Mesh.TriangleCut
import Purelib.Geometry.Plane.Point.Segment
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle
public import Purelib.Geometry.Triangles.Crossing.Chain
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.Membership
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.Nat.Subtraction
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Geometry.Triangles.SignedArea

/-! # Original line cuts and rectangle insertion

Retain the original corner insertions, crossing refinements and ordered
line cuts, together with their indexed side descendants.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes (EdgeReordering OrientedEdge OrientedTriangle pairedEdgeOccurrences)
open Purelib.Topology.Surface.Sewing
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea coordinateTriangleArea_cyclic)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Projective.Hermitian (HermitianForm distanceSqForm)

set_option genInjectivity false in
/-- A point on a bounded original edge or in the strict barycentric interior.

The three edge cases retain their original endpoint order and include both
endpoint ties. The interior case retains the original positive-weight point.
-/
inductive Insertion (query a b c : Point Rational) where
  /-- Locate the point on the original second-to-third edge, including its endpoints. -/
  | secondThird (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
      (reading : Affine.affineCombination (1 - time) b time c = query)
  /-- Locate the point on the original third-to-first edge, including its endpoints. -/
  | thirdFirst (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
      (reading : Affine.affineCombination (1 - time) c time a = query)
  /-- Locate the point on the original first-to-second edge, including its endpoints. -/
  | firstSecond (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
      (reading : Affine.affineCombination (1 - time) a time b = query)
  /-- Retain the exact query with strictly positive original barycentric weights. -/
  | interior (value : InteriorPoint a b c) (reading : value.point = query)

constructive_injectivity Insertion

/-- Recover executable original weights from a closed barycentric containment proof.

The decision is computed from the original coordinates; the erased existence
proof only rules out its certified rejection branch.
-/
def cornerWeights (box : Box) (triangle : CoordinateTriangle)
    (inside : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third)) (i : Fin 4) :
    LiesOnTriangle.Weights (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third) :=
  match LiesOnTriangle.decideMembership (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third) with
  | .inside weights => weights
  | .outside reject => (reject (inside i)).elim

/-- Classify the same retained weights into an original edge or an interior star.

The zero-weight branches select an actual bounded original edge and preserve
endpoint ties. The final branch retains the same three positive coefficients.
-/
def insertion {query a b c : Point Rational} (weights : LiesOnTriangle.Weights query a b c) :
    Insertion query a b c := by
  if firstZero : weights.firstWeight = 0 then
    have complement : 1 - weights.thirdWeight = weights.secondWeight := by
      calc
        _ = (weights.firstWeight + weights.secondWeight + weights.thirdWeight) - weights.thirdWeight := by
          rw [weights.normalized]
        _ = _ := by rw [firstZero]; ring1
    have upper : weights.thirdWeight ≤ 1 := Arithmetic.le_of_sub_nonneg_direct (by
      rw [complement]
      exact weights.secondNonnegative)
    refine .secondThird weights.thirdWeight weights.thirdNonnegative upper ?_
    apply Eq.trans _ weights.readback
    dsimp only [LiesOnTriangle.Weights.firstWeight, LiesOnTriangle.Weights.secondWeight,
      LiesOnTriangle.Weights.thirdWeight] at firstZero complement ⊢
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;>
      rw [complement, firstZero] <;> ring1
  else if secondZero : weights.secondWeight = 0 then
    have complement : 1 - weights.firstWeight = weights.thirdWeight := by
      calc
        _ = (weights.firstWeight + weights.secondWeight + weights.thirdWeight) - weights.firstWeight := by
          rw [weights.normalized]
        _ = _ := by rw [secondZero]; ring1
    have upper : weights.firstWeight ≤ 1 := Arithmetic.le_of_sub_nonneg_direct (by
      rw [complement]
      exact weights.thirdNonnegative)
    refine .thirdFirst weights.firstWeight weights.firstNonnegative upper ?_
    apply Eq.trans _ weights.readback
    dsimp only [LiesOnTriangle.Weights.firstWeight, LiesOnTriangle.Weights.secondWeight,
      LiesOnTriangle.Weights.thirdWeight] at secondZero complement ⊢
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;>
      rw [complement, secondZero] <;> ring1
  else if thirdZero : weights.thirdWeight = 0 then
    have complement : 1 - weights.secondWeight = weights.firstWeight := by
      calc
        _ = (weights.firstWeight + weights.secondWeight + weights.thirdWeight) - weights.secondWeight := by
          rw [weights.normalized]
        _ = _ := by rw [thirdZero]; ring1
    have upper : weights.secondWeight ≤ 1 := Arithmetic.le_of_sub_nonneg_direct (by
      rw [complement]
      exact weights.firstNonnegative)
    refine .firstSecond weights.secondWeight weights.secondNonnegative upper ?_
    apply Eq.trans _ weights.readback
    dsimp only [LiesOnTriangle.Weights.firstWeight, LiesOnTriangle.Weights.secondWeight,
      LiesOnTriangle.Weights.thirdWeight] at thirdZero complement ⊢
    apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;>
      rw [complement, thirdZero] <;> ring1
  else
    exact .interior ⟨⟨weights.firstWeight, lt_of_le_of_ne weights.firstNonnegative (Ne.symm firstZero)⟩,
      ⟨weights.secondWeight, lt_of_le_of_ne weights.secondNonnegative (Ne.symm secondZero)⟩,
      ⟨weights.thirdWeight, lt_of_le_of_ne weights.thirdNonnegative (Ne.symm thirdZero)⟩,
      weights.normalized, query, weights.readback.symm⟩ rfl

/-- Classify one of the same original box's four ordered corner occurrences. -/
def cornerInsertion (box : Box) (triangle : CoordinateTriangle)
    (inside : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third)) (i : Fin 4) :
    Insertion (point (Corners.sideStart box i))
      (point triangle.first) (point triangle.second) (point triangle.third) :=
  insertion (cornerWeights box triangle inside i)

/-- Membership in one of the two ordered children of a bounded original edge split.

The first child uses the original first endpoint and the second uses the
original second endpoint. The supplied middle point is retained directly,
including the two endpoint cases and their degenerate child occurrence.
-/
abbrev EdgeChild (a b c middle query : Point Rational) (index : Fin 2) : Prop :=
  if index.val = 0 then LiesOnTriangle query a middle c else LiesOnTriangle query middle b c

/-- Select a covering child of an original bounded edge split from retained parent weights.

The endpoint branches retain the unchanged child at index one or zero.
For a strict split, the existing segment selector computes its two ratios
using the same original weights and the supplied middle-point cache.
-/
def edgeSelect {a b c middle query : Point Rational} (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (middle_eq : middle = Affine.affineCombination (1 - time) a time b)
    (weights : LiesOnTriangle.Weights query a b c) :
    { index : Fin 2 // EdgeChild a b c middle query index } := by
  if start : time = 0 then
    have middleStart : middle = a := by
      rw [middle_eq, start]
      apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
    refine ⟨1, ?_⟩
    change LiesOnTriangle query middle b c
    rw [middleStart]
    exact weights.contains
  else if finish : time = 1 then
    have middleFinish : middle = b := by
      rw [middle_eq, finish]
      apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
    refine ⟨0, ?_⟩
    change LiesOnTriangle query a middle c
    rw [middleFinish]
    exact weights.contains
  else
    have positive : 0 < time := lt_of_le_of_ne lower (Ne.symm start)
    have belowOne : time < 1 := lt_of_le_of_ne upper finish
    let segment : SegmentPoint a b := ⟨time, positive, belowOne, middle, middle_eq⟩
    exact segment.locate c query weights.firstWeight weights.secondWeight weights.thirdWeight
      weights.firstNonnegative weights.secondNonnegative weights.thirdNonnegative
      weights.normalized weights.readback

/-- Either ordered child of a bounded edge split is contained in the original parent.

The proof composes each child's barycentric weights with the same original
endpoints and the retained bounded interpolation point. Degenerate parents,
coincident endpoints and split fractions zero or one are included.
-/
theorem edgeChild_inside {a b c middle query : Point Rational} (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (middle_eq : middle = Affine.affineCombination (1 - time) a time b)
    (index : Fin 2) (inside : EdgeChild a b c middle query index) :
    LiesOnTriangle query a b c := by
  have first : LiesOnTriangle a a b c := by
    refine LiesOnTriangle.ofWeights a a b c 1 0 0 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  have second : LiesOnTriangle b a b c := by
    refine LiesOnTriangle.ofWeights b a b c 0 1 0 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  have third : LiesOnTriangle c a b c := by
    refine LiesOnTriangle.ofWeights c a b c 0 0 1 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  have interpolated : LiesOnTriangle middle a b c := by
    rw [middle_eq]
    exact LiesOnTriangle.segment time lower upper first second
  have contained : ∀ child : Fin 2, EdgeChild a b c middle query child → LiesOnTriangle query a b c := by
    intro child
    refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) child
    · intro childInside
      exact LiesOnTriangle.trans childInside first interpolated third
    · intro childInside
      exact LiesOnTriangle.trans childInside interpolated second third
  exact contained index inside

/-- The two ordered bounded edge children cover exactly the original closed triangle.

The forward direction recovers executable weights by the existing membership
decision and runs the actual child selector. The reverse direction composes
child containment into the same original triangle.
-/
theorem edge_partition {a b c middle query : Point Rational} (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (middle_eq : middle = Affine.affineCombination (1 - time) a time b) :
    LiesOnTriangle query a b c ↔ ∃ index : Fin 2, EdgeChild a b c middle query index := by
  constructor
  · intro inside
    cases LiesOnTriangle.decideMembership query a b c with
    | inside weights =>
        let selected := edgeSelect time lower upper middle_eq weights
        exact ⟨selected.val, selected.property⟩
    | outside reject => exact (reject inside).elim
  · intro ⟨index, inside⟩
    exact edgeChild_inside time lower upper middle_eq index inside

/-- The two ordered edge children have the original signed determinant times their actual fractions.

The identities use the retained split point and hold also at the two endpoint
fractions and for degenerate or negatively oriented original triangles.
-/
theorem edge_area_factors {a b c middle : Point Rational} (time : Rational)
    (middle_eq : middle = Affine.affineCombination (1 - time) a time b) :
    positionDeterminant (displacement a middle) (displacement a c) =
      time * positionDeterminant (displacement a b) (displacement a c) ∧
    positionDeterminant (displacement middle b) (displacement middle c) =
      (1 - time) * positionDeterminant (displacement a b) (displacement a c) := by
  rw [middle_eq]
  dsimp only [Affine.affineCombination, displacement, positionDeterminant]
  exact ⟨by ring1, by ring1⟩

/-- Construct the ordered coordinate children at the same original insertion point.

A bounded edge position produces the two cyclically oriented edge children,
including degenerate endpoint occurrences. A strict interior position
produces the three original-edge star children in their cyclic order.
-/
@[expose] def children (parent : CoordinateTriangle) (inserted : Canonical)
    (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third)) :
    List CoordinateTriangle :=
  match position with
  | .secondThird _ _ _ _ =>
      [⟨parent.second, inserted, parent.first⟩, ⟨inserted, parent.third, parent.first⟩]
  | .thirdFirst _ _ _ _ =>
      [⟨parent.third, inserted, parent.second⟩, ⟨inserted, parent.first, parent.second⟩]
  | .firstSecond _ _ _ _ =>
      [⟨parent.first, inserted, parent.third⟩, ⟨inserted, parent.second, parent.third⟩]
  | .interior _ _ =>
      [⟨parent.first, parent.second, inserted⟩, ⟨parent.second, parent.third, inserted⟩,
        ⟨parent.third, parent.first, inserted⟩]

/-- Closed containment at the literal three coordinates of an oriented face. -/
abbrev FaceContains (face : CoordinateTriangle) (query : Point Rational) : Prop :=
  LiesOnTriangle query (point face.first) (point face.second) (point face.third)

/-- The two literal ordered coordinate children cover exactly the original edge-split triangle. -/
theorem edgeChildren_cover {a b c middle : Canonical} (query : Point Rational) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (middle_eq : point middle = Affine.affineCombination (1 - time) (point a) time (point b)) :
    LiesOnTriangle query (point a) (point b) (point c) ↔
      ∃ face ∈ ([⟨a, middle, c⟩, ⟨middle, b, c⟩] : List CoordinateTriangle), FaceContains face query := by
  constructor
  · intro inside
    obtain ⟨index, selected⟩ := (edge_partition time lower upper middle_eq).mp inside
    have adopt : ∀ index : Fin 2, EdgeChild (point a) (point b) (point c) (point middle) query index →
        ∃ face ∈ ([⟨a, middle, c⟩, ⟨middle, b, c⟩] : List CoordinateTriangle), FaceContains face query := by
      intro index
      refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) index
      · intro member
        exact ⟨⟨a, middle, c⟩, List.Mem.head _, member⟩
      · intro member
        exact ⟨⟨middle, b, c⟩, List.Mem.tail _ (List.Mem.head _), member⟩
    exact adopt index selected
  · intro ⟨face, member, inside⟩
    cases member with
    | head => exact edgeChild_inside time lower upper middle_eq 0 inside
    | tail _ member =>
        cases member with
        | head => exact edgeChild_inside time lower upper middle_eq 1 inside
        | tail _ impossible => nomatch impossible

/-- Each original vertex has its evident barycentric membership in the original triangle. -/
theorem vertices_inside (a b c : Point Rational) :
    LiesOnTriangle a a b c ∧ LiesOnTriangle b a b c ∧ LiesOnTriangle c a b c := by
  constructor
  · refine LiesOnTriangle.ofWeights a a b c 1 0 0 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  constructor
  · refine LiesOnTriangle.ofWeights b a b c 0 1 0 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1
  · refine LiesOnTriangle.ofWeights c a b c 0 0 1 (by decide) (by decide) (by decide) (by decide) ?_
    apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1

/-- The three literal original-edge star children cover exactly the original triangle. -/
theorem starChildren_cover {a b c inserted : Canonical} (query : Point Rational)
    (value : InteriorPoint (point a) (point b) (point c)) (reading : value.point = point inserted) :
    LiesOnTriangle query (point a) (point b) (point c) ↔
      ∃ face ∈ ([⟨a, b, inserted⟩, ⟨b, c, inserted⟩, ⟨c, a, inserted⟩] : List CoordinateTriangle),
        FaceContains face query := by
  constructor
  · intro inside
    obtain ⟨index, selected⟩ := value.covers query inside
    have adopt : ∀ index : Fin 3, value.ChildContains query index →
        ∃ face ∈ ([⟨a, b, inserted⟩, ⟨b, c, inserted⟩, ⟨c, a, inserted⟩] : List CoordinateTriangle),
          FaceContains face query := by
      intro index
      refine Fin.cases ?_ (fun first => Fin.cases ?_ (fun second =>
        Fin.cases ?_ (fun empty => Fin.elim0 empty) second) first) index
      · intro member
        change LiesOnTriangle query (point a) (point b) value.point at member
        rw [reading] at member
        exact ⟨⟨a, b, inserted⟩, List.Mem.head _, member⟩
      · intro member
        change LiesOnTriangle query (point b) (point c) value.point at member
        rw [reading] at member
        exact ⟨⟨b, c, inserted⟩, List.Mem.tail _ (List.Mem.head _), member⟩
      · intro member
        change LiesOnTriangle query (point c) (point a) value.point at member
        rw [reading] at member
        exact ⟨⟨c, a, inserted⟩, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), member⟩
    exact adopt index selected
  · intro ⟨face, member, inside⟩
    have vertices := vertices_inside (point a) (point b) (point c)
    have middle : LiesOnTriangle (point inserted) (point a) (point b) (point c) := by
      rw [← reading]
      exact value.contains
    cases member with
    | head => exact LiesOnTriangle.trans inside vertices.1 vertices.2.1 middle
    | tail _ member =>
        cases member with
        | head => exact LiesOnTriangle.trans inside vertices.2.1 vertices.2.2 middle
        | tail _ member =>
            cases member with
            | head => exact LiesOnTriangle.trans inside vertices.2.2 vertices.1 middle
            | tail _ impossible => nomatch impossible

/-- The ordered original-coordinate insertion children cover exactly the parent triangle.

Each edge branch uses its actual bounded split and cyclic parent order. The
interior branch uses the same cached positive barycentric star. Closed
coverage includes original boundary points and degenerate edge children.
-/
theorem children_cover (parent : CoordinateTriangle) (inserted : Canonical)
    (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third))
    (query : Point Rational) :
    FaceContains parent query ↔ ∃ face ∈ children parent inserted position, FaceContains face query := by
  cases position with
  | secondThird time lower upper reading =>
      change LiesOnTriangle query (point parent.first) (point parent.second) (point parent.third) ↔
        ∃ face ∈ ([⟨parent.second, inserted, parent.first⟩,
          ⟨inserted, parent.third, parent.first⟩] : List CoordinateTriangle), FaceContains face query
      have cover := edgeChildren_cover (a := parent.second) (b := parent.third) (c := parent.first)
        (middle := inserted) query time lower upper reading.symm
      constructor
      · intro inside
        exact cover.mp inside.rotate
      · intro inside
        exact (cover.mpr inside).rotate.rotate
  | thirdFirst time lower upper reading =>
      change LiesOnTriangle query (point parent.first) (point parent.second) (point parent.third) ↔
        ∃ face ∈ ([⟨parent.third, inserted, parent.second⟩,
          ⟨inserted, parent.first, parent.second⟩] : List CoordinateTriangle), FaceContains face query
      have cover := edgeChildren_cover (a := parent.third) (b := parent.first) (c := parent.second)
        (middle := inserted) query time lower upper reading.symm
      constructor
      · intro inside
        exact cover.mp inside.rotate.rotate
      · intro inside
        exact (cover.mpr inside).rotate
  | firstSecond time lower upper reading =>
      exact edgeChildren_cover query time lower upper reading.symm
  | interior value reading =>
      exact starChildren_cover query value reading

/-- The two actual ordered edge children retain the original signed coordinate area. -/
private theorem edge_area_sum (a b c inserted : Canonical) (time : Rational)
    (reading : Affine.affineCombination (1 - time) (point a) time (point b) = point inserted) :
    CoordinateFan.areaSum [⟨a, inserted, c⟩, ⟨inserted, b, c⟩] =
      coordinateTriangleArea a b c := by
  have horizontal := congrArg Point.x reading
  have vertical := congrArg Point.y reading
  change (1 - time) * a.re + time * b.re = inserted.re at horizontal
  change (1 - time) * a.im + time * b.im = inserted.im at vertical
  dsimp only [CoordinateFan.areaSum, coordinateTriangleArea]
  rw [← horizontal, ← vertical]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The ordered insertion children have exactly the parent's signed coordinate area.

Both bounded-edge children and all three star children contribute in their
actual retained order. The identity includes zero-area and negative faces.
-/
theorem children_area (parent : CoordinateTriangle) (inserted : Canonical)
    (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third)) :
    CoordinateFan.areaSum (children parent inserted position) =
      coordinateTriangleArea parent.first parent.second parent.third := by
  cases position with
  | secondThird time lower upper reading =>
      exact (edge_area_sum parent.second parent.third parent.first inserted time reading).trans
        (coordinateTriangleArea_cyclic
          parent.first parent.second parent.third)
  | thirdFirst time lower upper reading =>
      exact (edge_area_sum parent.third parent.first parent.second inserted time reading).trans
        (coordinateTriangleArea_cyclic
          parent.third parent.first parent.second).symm
  | firstSecond time lower upper reading =>
      exact edge_area_sum parent.first parent.second parent.third inserted time reading
  | interior value reading =>
      dsimp only [children, CoordinateFan.areaSum, coordinateTriangleArea]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

namespace DiagonalCrossing

set_option genInjectivity false in
/-- An original point with a bounded affine parameter on an original segment. -/
structure SegmentPosition (query first last : Canonical) where
  /-- Parameter along the original ordered segment. -/
  time : Rational
  /-- The parameter has the original closed segment bounds. -/
  lower : 0 ≤ time
  /-- The parameter does not exceed the final endpoint. -/
  upper : time ≤ 1
  /-- The original affine segment reads back the same query coordinate. -/
  reading : Affine.affineCombination (1 - time) (point first) time (point last) = point query

constructive_injectivity SegmentPosition

end DiagonalCrossing

set_option genInjectivity false in
/-- A common bounded point on the two original diagonals of four ordered coordinates.

Both fractions and the exact same intersection coordinate are retained.
Endpoint intersections, coincident vertices and collapsed diagonals are
permitted; no strict crossing or orientation is asserted by the record.
-/
structure DiagonalCrossing (a b c d : Canonical) where
  /-- The same actual coordinate on both diagonals. -/
  crossing : Canonical
  /-- Bounded position along the original first-to-third diagonal. -/
  first : DiagonalCrossing.SegmentPosition crossing a c
  /-- Bounded position along the original second-to-fourth diagonal. -/
  second : DiagonalCrossing.SegmentPosition crossing b d

constructive_injectivity DiagonalCrossing

namespace DiagonalCrossing

/-- Fraction along the original first-to-third diagonal. -/
abbrev firstTime {a b c d : Canonical} (value : DiagonalCrossing a b c d) : Rational := value.first.time

/-- Fraction along the original second-to-fourth diagonal. -/
abbrev secondTime {a b c d : Canonical} (value : DiagonalCrossing a b c d) : Rational := value.second.time

/-- The first fraction is nonnegative. -/
theorem firstLower {a b c d : Canonical} (value : DiagonalCrossing a b c d) : 0 ≤ value.firstTime :=
  value.first.lower

/-- The first fraction is at most one. -/
theorem firstUpper {a b c d : Canonical} (value : DiagonalCrossing a b c d) : value.firstTime ≤ 1 :=
  value.first.upper

/-- The second fraction is nonnegative. -/
theorem secondLower {a b c d : Canonical} (value : DiagonalCrossing a b c d) : 0 ≤ value.secondTime :=
  value.second.lower

/-- The second fraction is at most one. -/
theorem secondUpper {a b c d : Canonical} (value : DiagonalCrossing a b c d) : value.secondTime ≤ 1 :=
  value.second.upper

/-- The retained coordinate is the actual first diagonal point. -/
theorem first_eq {a b c d : Canonical} (value : DiagonalCrossing a b c d) :
    point value.crossing = Affine.affineCombination (1 - value.firstTime) (point a) value.firstTime (point c) :=
  value.first.reading.symm

/-- The same coordinate is the actual second diagonal point. -/
theorem second_eq {a b c d : Canonical} (value : DiagonalCrossing a b c d) :
    point value.crossing = Affine.affineCombination (1 - value.secondTime) (point b) value.secondTime (point d) :=
  value.second.reading.symm

end DiagonalCrossing

/-- The original box diagonals share their actual affine midpoint.

Both retained parameters are one half, and the crossing is constructed
from the original lower-left and upper-right corners. Collapsed sides and
coincident box corners remain valid.
-/
def DiagonalCrossing.box (box : Box) :
    DiagonalCrossing (Corners.sideStart box 0) (Corners.sideStart box 1)
      (Corners.sideStart box 2) (Corners.sideStart box 3) := by
  let midpoint := CoordinateFan.coordinate (Affine.affineCombination (1 - (1 / 2 : Rational))
    (point (Corners.sideStart box 0)) (1 / 2) (point (Corners.sideStart box 2)))
  refine ⟨midpoint, ⟨1 / 2, by decide, by decide, ?_⟩, ⟨1 / 2, by decide, by decide, ?_⟩⟩
  · apply Point.ext <;> rfl
  · have half : (1 : Rational) - 1 / 2 = 1 / 2 := by decide
    apply Point.ext
    · change (1 - 1 / 2) * box.xUpper + (1 / 2) * box.xLower =
        (1 - 1 / 2) * box.xLower + (1 / 2) * box.xUpper
      rw [half]
      ring1
    · change (1 - 1 / 2) * box.yLower + (1 / 2) * box.yUpper =
        (1 - 1 / 2) * box.yLower + (1 / 2) * box.yUpper
      rfl

/-- The explicit original box crossing lies halfway along its first diagonal. -/
theorem DiagonalCrossing.box_firstTime (box : Box) : (DiagonalCrossing.box box).firstTime = 1 / 2 := by rfl

/-- Reversing a bounded affine segment retains the same actual point. -/
theorem reverse_point (a b : Point Rational) (time : Rational) :
    Affine.affineCombination (1 - time) a time b =
      Affine.affineCombination (1 - (1 - time)) b (1 - time) a := by
  apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- The complementary fraction of a bounded fraction remains bounded. -/
theorem reverse_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ 1 - time ∧ 1 - time ≤ 1 := by
  refine ⟨Arithmetic.sub_nonneg_direct upper, Arithmetic.le_of_sub_nonneg_direct ?_⟩
  have same : (1 : Rational) - (1 - time) = time := by ring1
  rw [same]
  exact lower

/-- Membership in one of the four triangles around the retained diagonal intersection. -/
abbrev CrossingStar (a b c d middle query : Point Rational) : Prop :=
  LiesOnTriangle query a b middle ∨ LiesOnTriangle query b c middle ∨
    LiesOnTriangle query c d middle ∨ LiesOnTriangle query d a middle

/-- The first diagonal pair covers exactly the four intersection-star triangles. -/
theorem firstDiagonal_star (a b c d middle query : Point Rational) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : middle = Affine.affineCombination (1 - time) a time c) :
    (LiesOnTriangle query a b c ∨ LiesOnTriangle query a c d) ↔ CrossingStar a b c d middle query := by
  have reverse := reverse_bounds time lower upper
  have reversed : middle = Affine.affineCombination (1 - (1 - time)) c (1 - time) a :=
    reading.trans (reverse_point a c time)
  have leftSplit := edge_partition (1 - time) reverse.1 reverse.2 (a := c) (b := a) (c := b)
    (middle := middle) (query := query) reversed
  have rightSplit := edge_partition time lower upper (a := a) (b := c) (c := d)
    (middle := middle) (query := query) reading
  constructor
  · intro original
    rcases original with left | right
    · obtain ⟨index, child⟩ := leftSplit.mp left.rotate.rotate
      have select : ∀ index : Fin 2, EdgeChild c a b middle query index → CrossingStar a b c d middle query := by
        intro index
        refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) index
        · intro inside
          exact .inr (.inl inside.rotate.rotate)
        · intro inside
          exact .inl inside.rotate
      exact select index child
    · obtain ⟨index, child⟩ := rightSplit.mp right
      have select : ∀ index : Fin 2, EdgeChild a c d middle query index → CrossingStar a b c d middle query := by
        intro index
        refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) index
        · intro inside
          exact .inr (.inr (.inr inside.rotate.rotate))
        · intro inside
          exact .inr (.inr (.inl inside.rotate))
      exact select index child
  · intro star
    rcases star with first | second | third | fourth
    · exact .inl ((leftSplit.mpr ⟨1, first.rotate.rotate⟩).rotate)
    · exact .inl ((leftSplit.mpr ⟨0, second.rotate⟩).rotate)
    · exact .inr (rightSplit.mpr ⟨1, third.rotate.rotate⟩)
    · exact .inr (rightSplit.mpr ⟨0, fourth.rotate⟩)

/-- The second diagonal pair covers exactly the same four intersection-star triangles. -/
private theorem secondDiagonal_star (a b c d middle query : Point Rational) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : middle = Affine.affineCombination (1 - time) b time d) :
    (LiesOnTriangle query a b d ∨ LiesOnTriangle query b c d) ↔ CrossingStar a b c d middle query := by
  have reverse := reverse_bounds time lower upper
  have reversed : middle = Affine.affineCombination (1 - (1 - time)) d (1 - time) b :=
    reading.trans (reverse_point b d time)
  have leftSplit := edge_partition time lower upper (a := b) (b := d) (c := a)
    (middle := middle) (query := query) reading
  have rightSplit := edge_partition (1 - time) reverse.1 reverse.2 (a := d) (b := b) (c := c)
    (middle := middle) (query := query) reversed
  constructor
  · intro original
    rcases original with left | right
    · obtain ⟨index, child⟩ := leftSplit.mp left.rotate
      have select : ∀ index : Fin 2, EdgeChild b d a middle query index → CrossingStar a b c d middle query := by
        intro index
        refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) index
        · intro inside
          exact .inl inside.rotate.rotate
        · intro inside
          exact .inr (.inr (.inr inside.rotate))
      exact select index child
    · obtain ⟨index, child⟩ := rightSplit.mp right.rotate.rotate
      have select : ∀ index : Fin 2, EdgeChild d b c middle query index → CrossingStar a b c d middle query := by
        intro index
        refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) index
        · intro inside
          exact .inr (.inr (.inl inside.rotate.rotate))
        · intro inside
          exact .inr (.inl inside.rotate)
      exact select index child
  · intro star
    rcases star with first | second | third | fourth
    · exact .inl ((leftSplit.mpr ⟨0, first.rotate⟩).rotate.rotate)
    · exact .inr ((rightSplit.mpr ⟨1, second.rotate.rotate⟩).rotate)
    · exact .inr ((rightSplit.mpr ⟨0, third.rotate⟩).rotate)
    · exact .inl ((leftSplit.mpr ⟨1, fourth.rotate.rotate⟩).rotate.rotate)

namespace DiagonalCrossing

/-- Both ordered diagonal pairs have exactly the same closed geometric coverage.

The proof splits each actual diagonal at the same retained bounded point and
compares the resulting four cyclically ordered star triangles. Tangencies and
collapsed cases retain their original occurrences.
-/
theorem cover {a b c d : Canonical} (crossing : DiagonalCrossing a b c d) (query : Point Rational) :
    (LiesOnTriangle query (point a) (point b) (point c) ∨
      LiesOnTriangle query (point a) (point c) (point d)) ↔
    (LiesOnTriangle query (point a) (point b) (point d) ∨
      LiesOnTriangle query (point b) (point c) (point d)) :=
  (firstDiagonal_star _ _ _ _ _ query crossing.firstTime crossing.firstLower crossing.firstUpper
    crossing.first_eq).trans
    (secondDiagonal_star _ _ _ _ _ query crossing.secondTime crossing.secondLower crossing.secondUpper
      crossing.second_eq).symm

/-- The two ordered diagonal pairs have the same signed coordinate area. -/
theorem area (a b c d : Canonical) :
    CoordinateFan.areaSum [⟨a, b, c⟩, ⟨a, c, d⟩] =
      CoordinateFan.areaSum [⟨a, b, d⟩, ⟨b, c, d⟩] := by
  dsimp only [CoordinateFan.areaSum, coordinateTriangleArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

end DiagonalCrossing

/-- An oriented face is a cyclic presentation of the same three original coordinates. -/
abbrev CyclicFace (face : CoordinateTriangle) (a b c : Canonical) : Prop :=
  face = ⟨a, b, c⟩ ∨ face = ⟨b, c, a⟩ ∨ face = ⟨c, a, b⟩

/-- A cyclic face presentation preserves closed geometric containment. -/
theorem CyclicFace.cover {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : CyclicFace face a b c) (query : Point Rational) :
    FaceContains face query ↔ LiesOnTriangle query (point a) (point b) (point c) := by
  rcases cycle with same | same | same
  · cases same
    exact Iff.rfl
  · cases same
    exact ⟨fun inside => inside.rotate.rotate, fun inside => inside.rotate⟩
  · cases same
    exact ⟨fun inside => inside.rotate, fun inside => inside.rotate.rotate⟩

/-- A cyclic face presentation preserves its original signed coordinate area. -/
theorem CyclicFace.area {face : CoordinateTriangle} {a b c : Canonical} (cycle : CyclicFace face a b c) :
    coordinateTriangleArea face.first face.second face.third = coordinateTriangleArea a b c := by
  rcases cycle with same | same | same
  · cases same
    rfl
  · cases same
    exact coordinateTriangleArea_cyclic a b c
  · cases same
    exact (coordinateTriangleArea_cyclic c a b).symm

/-- Signed coordinate area of one retained face occurrence. -/
private abbrev faceArea (face : CoordinateTriangle) : Rational :=
  coordinateTriangleArea face.first face.second face.third

/-- Replacing one retained face with an equal-coverage face preserves the ordered union. -/
private theorem replaceOne_cover (before after : List CoordinateTriangle)
    (old new : CoordinateTriangle) (query : Point Rational)
    (same : FaceContains old query ↔ FaceContains new query) :
    (∃ face ∈ before ++ old :: after, FaceContains face query) ↔
      ∃ face ∈ before ++ new :: after, FaceContains face query := by
  have transfer (old new : CoordinateTriangle) (mapping : FaceContains old query → FaceContains new query)
      (source : ∃ face ∈ before ++ old :: after, FaceContains face query) :
      ∃ face ∈ before ++ new :: after, FaceContains face query := by
    obtain ⟨face, member, inside⟩ := source
    rcases Membership.mem_append.mp member with inBefore | rest
    · exact ⟨face, Membership.mem_append.mpr (.inl inBefore), inside⟩
    · rcases Membership.mem_cons.mp rest with equal | inAfter
      · subst face
        exact ⟨new, Membership.mem_append.mpr (.inr (List.Mem.head _)), mapping inside⟩
      · exact ⟨face, Membership.mem_append.mpr (.inr (List.Mem.tail _ inAfter)), inside⟩
  exact ⟨transfer old new same.mp, transfer new old same.mpr⟩

/-- Replacing one occurrence with an equal-area face preserves the full ordered area sum. -/
private theorem replaceOne_area (before after : List CoordinateTriangle)
    (old new : CoordinateTriangle) (same : faceArea old = faceArea new) :
    CoordinateFan.areaSum (before ++ old :: after) = CoordinateFan.areaSum (before ++ new :: after) := by
  induction before with
  | nil =>
      change faceArea old + CoordinateFan.areaSum after = faceArea new + CoordinateFan.areaSum after
      rw [same]
  | cons face rest retained =>
      change faceArea face + CoordinateFan.areaSum (rest ++ old :: after) =
        faceArea face + CoordinateFan.areaSum (rest ++ new :: after)
      rw [retained]

/-- Replacing two retained occurrences with an equal-coverage pair preserves the full ordered union. -/
private theorem replacePair_cover (before between after : List CoordinateTriangle)
    (left right newLeft newRight : CoordinateTriangle) (query : Point Rational)
    (pair : (FaceContains left query ∨ FaceContains right query) ↔
      (FaceContains newLeft query ∨ FaceContains newRight query)) :
    (∃ face ∈ before ++ (left :: (between ++ right :: after)), FaceContains face query) ↔
      ∃ face ∈ before ++ (newLeft :: (between ++ newRight :: after)), FaceContains face query := by
  have transfer (left right newLeft newRight : CoordinateTriangle)
      (mapping : FaceContains left query ∨ FaceContains right query →
        FaceContains newLeft query ∨ FaceContains newRight query)
      (source : ∃ face ∈ before ++ (left :: (between ++ right :: after)), FaceContains face query) :
      ∃ face ∈ before ++ (newLeft :: (between ++ newRight :: after)), FaceContains face query := by
    obtain ⟨face, member, inside⟩ := source
    rcases Membership.mem_append.mp member with inBefore | rest
    · exact ⟨face, Membership.mem_append.mpr (.inl inBefore), inside⟩
    · rcases Membership.mem_cons.mp rest with same | rest
      · subst face
        rcases mapping (.inl inside) with newInside | newInside
        · exact ⟨newLeft, Membership.mem_append.mpr (.inr (List.Mem.head _)), newInside⟩
        · exact ⟨newRight, Membership.mem_append.mpr (.inr (List.Mem.tail _
            (Membership.mem_append.mpr (.inr (List.Mem.head _))))), newInside⟩
      · rcases Membership.mem_append.mp rest with inBetween | rest
        · exact ⟨face, Membership.mem_append.mpr (.inr (List.Mem.tail _
            (Membership.mem_append.mpr (.inl inBetween)))), inside⟩
        · rcases Membership.mem_cons.mp rest with same | inAfter
          · subst face
            rcases mapping (.inr inside) with newInside | newInside
            · exact ⟨newLeft, Membership.mem_append.mpr (.inr (List.Mem.head _)), newInside⟩
            · exact ⟨newRight, Membership.mem_append.mpr (.inr (List.Mem.tail _
                (Membership.mem_append.mpr (.inr (List.Mem.head _))))), newInside⟩
          · exact ⟨face, Membership.mem_append.mpr (.inr (List.Mem.tail _
              (Membership.mem_append.mpr (.inr (List.Mem.tail _ inAfter))))), inside⟩
  exact ⟨transfer left right newLeft newRight pair.mp, transfer newLeft newRight left right pair.mpr⟩

/-- A cyclically presented crossing pair covers the same region after its actual diagonal flip. -/
private theorem diagonalPair_cover {a b c d : Canonical} {left right newLeft newRight : CoordinateTriangle}
    (first : CyclicFace left a b c) (second : CyclicFace right a c d)
    (newFirst : CyclicFace newLeft a b d) (newSecond : CyclicFace newRight b c d)
    (crossing : DiagonalCrossing a b c d) (query : Point Rational) :
    (FaceContains left query ∨ FaceContains right query) ↔
      (FaceContains newLeft query ∨ FaceContains newRight query) := by
  constructor
  · intro source
    have target := (crossing.cover query).mp (by
      rcases source with firstInside | secondInside
      · exact .inl ((first.cover query).mp firstInside)
      · exact .inr ((second.cover query).mp secondInside))
    rcases target with firstInside | secondInside
    · exact .inl ((newFirst.cover query).mpr firstInside)
    · exact .inr ((newSecond.cover query).mpr secondInside)
  · intro target
    have source := (crossing.cover query).mpr (by
      rcases target with firstInside | secondInside
      · exact .inl ((newFirst.cover query).mp firstInside)
      · exact .inr ((newSecond.cover query).mp secondInside))
    rcases source with firstInside | secondInside
    · exact .inl ((first.cover query).mpr firstInside)
    · exact .inr ((second.cover query).mpr secondInside)

/-- A cyclically presented diagonal pair has the same signed-area sum after the flip. -/
private theorem diagonalPair_area {a b c d : Canonical} {left right newLeft newRight : CoordinateTriangle}
    (first : CyclicFace left a b c) (second : CyclicFace right a c d)
    (newFirst : CyclicFace newLeft a b d) (newSecond : CyclicFace newRight b c d) :
    faceArea left + faceArea right = faceArea newLeft + faceArea newRight := by
  have pair := DiagonalCrossing.area a b c d
  change coordinateTriangleArea a b c + (coordinateTriangleArea a c d + 0) =
    coordinateTriangleArea a b d + (coordinateTriangleArea b c d + 0) at pair
  calc
    _ = coordinateTriangleArea a b c + coordinateTriangleArea a c d :=
      congrArg₂ (· + ·) first.area second.area
    _ = coordinateTriangleArea a b c + (coordinateTriangleArea a c d + 0) := by ring1
    _ = coordinateTriangleArea a b d + (coordinateTriangleArea b c d + 0) := pair
    _ = coordinateTriangleArea a b d + coordinateTriangleArea b c d := by ring1
    _ = _ := congrArg₂ (· + ·) newFirst.area.symm newSecond.area.symm

/-- Replacing two retained occurrences of equal total area preserves the full ordered area fold. -/
private theorem replacePair_area (before between after : List CoordinateTriangle)
    (left right newLeft newRight : CoordinateTriangle)
    (pair : faceArea left + faceArea right = faceArea newLeft + faceArea newRight) :
    CoordinateFan.areaSum (before ++ (left :: (between ++ right :: after))) =
      CoordinateFan.areaSum (before ++ (newLeft :: (between ++ newRight :: after))) := by
  have center : ∀ middle : List CoordinateTriangle,
      CoordinateFan.areaSum (left :: (middle ++ right :: after)) =
        CoordinateFan.areaSum (newLeft :: (middle ++ newRight :: after)) := by
    intro middle
    induction middle with
    | nil =>
        change faceArea left + (faceArea right + CoordinateFan.areaSum after) =
          faceArea newLeft + (faceArea newRight + CoordinateFan.areaSum after)
        calc
          _ = (faceArea left + faceArea right) + CoordinateFan.areaSum after := by ring1
          _ = (faceArea newLeft + faceArea newRight) + CoordinateFan.areaSum after :=
            congrArg (fun value : Rational => value + CoordinateFan.areaSum after) pair
          _ = _ := by ring1
    | cons face rest retained =>
        change faceArea left + (faceArea face + CoordinateFan.areaSum (rest ++ right :: after)) =
          faceArea newLeft + (faceArea face + CoordinateFan.areaSum (rest ++ newRight :: after))
        calc
          _ = faceArea face + (faceArea left + CoordinateFan.areaSum (rest ++ right :: after)) := by ring1
          _ = faceArea face + (faceArea newLeft + CoordinateFan.areaSum (rest ++ newRight :: after)) :=
            congrArg (fun value : Rational => faceArea face + value) retained
          _ = _ := by ring1
  induction before with
  | nil => exact center between
  | cons face rest retained =>
      change faceArea face + CoordinateFan.areaSum (rest ++ (left :: (between ++ right :: after))) =
        faceArea face + CoordinateFan.areaSum (rest ++ (newLeft :: (between ++ newRight :: after)))
      rw [retained]

set_option genInjectivity false in
/-- A cyclic diagonal flip replacing `(left, right)` with `(newLeft, newRight)` through a bounded crossing. -/
structure DiagonalFlip (left right newLeft newRight : CoordinateTriangle) where
  /-- First vertex of the shared diagonal quad. -/
  a : Canonical
  /-- Second vertex of the quad. -/
  b : Canonical
  /-- Third vertex of the quad (opposite endpoint of the original diagonal). -/
  c : Canonical
  /-- Fourth vertex of the quad. -/
  d : Canonical
  /-- First original face cyclically presents `(a, b, c)`. -/
  first : CyclicFace left a b c
  /-- Second original face cyclically presents `(a, c, d)`. -/
  second : CyclicFace right a c d
  /-- First replacement face cyclically presents `(a, b, d)`. -/
  newFirst : CyclicFace newLeft a b d
  /-- Second replacement face cyclically presents `(b, c, d)`. -/
  newSecond : CyclicFace newRight b c d
  /-- Bounded crossing of the original and replacement diagonals. -/
  crossing : DiagonalCrossing a b c d

constructive_injectivity DiagonalFlip

set_option genInjectivity false in
/-- An ordered sequence of local insertions, cyclic presentations and flips in one original triangle.

Each insertion replaces one displayed face occurrence; each flip replaces
two displayed cyclic occurrences using their retained common crossing. The
unchanged list segments are retained; a cyclic step keeps its three original
coordinates. No global edge conformity is asserted.
-/
inductive Refinement (original : CoordinateTriangle) : List CoordinateTriangle → Type where
  /-- Start from the single original oriented face occurrence. -/
  | original : Refinement original [original]
  /-- Replace one actual occurrence by the ordered children of its original-coordinate insertion. -/
  | insert (before after : List CoordinateTriangle) (parent : CoordinateTriangle) (inserted : Canonical)
      (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third))
      (previous : Refinement original (before ++ parent :: after)) :
      Refinement original (before ++ (children parent inserted position ++ after))
  /-- Present one occurrence cyclically while preserving its actual original three coordinates. -/
  | cyclic (before after : List CoordinateTriangle) (a b c : Canonical)
      (old new : CoordinateTriangle) (first : CyclicFace old a b c) (second : CyclicFace new a b c)
      (previous : Refinement original (before ++ old :: after)) :
      Refinement original (before ++ new :: after)
  /-- Flip two displayed cyclic face occurrences through their retained bounded diagonal crossing. -/
  | flip (before between after : List CoordinateTriangle)
      (left right newLeft newRight : CoordinateTriangle)
      (step : DiagonalFlip left right newLeft newRight)
      (previous : Refinement original (before ++ (left :: (between ++ right :: after)))) :
      Refinement original (before ++ (newLeft :: (between ++ newRight :: after)))

constructive_injectivity Refinement

/-- Embed an actual ordered local refinement at one retained face occurrence.

The surrounding prefix and suffix are kept in order at every step. Each
local insertion, cyclic presentation and flip is replayed on the same
coordinate occurrences in the larger refinement; no aggregate area or
coverage equality is substituted for the local sequence.
-/
def Refinement.splice {original parent : CoordinateTriangle} {localFaces : List CoordinateTriangle}
    (inner : Refinement parent localFaces) (before after : List CoordinateTriangle)
    (previous : Refinement original (before ++ parent :: after)) :
    Refinement original (before ++ localFaces ++ after) :=
  match inner with
  | .original =>
      by simpa only [List.append_assoc, List.cons_append, List.nil_append] using previous
  | .insert front back face inserted position previousLocal => by
      have ih := Refinement.splice previousLocal before after previous
      have retained : Refinement original ((before ++ front) ++ face :: (back ++ after)) := by
        simpa only [List.append_assoc, List.cons_append] using ih
      have next := Refinement.insert (before ++ front) (back ++ after) face inserted position retained
      simpa only [List.append_assoc, List.cons_append] using next
  | .cyclic front back a b c old new first second previousLocal => by
      have ih := Refinement.splice previousLocal before after previous
      have retained : Refinement original ((before ++ front) ++ old :: (back ++ after)) := by
        simpa only [List.append_assoc, List.cons_append] using ih
      have next := Refinement.cyclic (before ++ front) (back ++ after) a b c old new first second retained
      simpa only [List.append_assoc, List.cons_append] using next
  | .flip front between back left right newLeft newRight step previousLocal => by
      have ih := Refinement.splice previousLocal before after previous
      have retained : Refinement original
          ((before ++ front) ++ (left :: (between ++ right :: (back ++ after)))) := by
        simpa only [List.append_assoc, List.cons_append] using ih
      have next := Refinement.flip (before ++ front) between (back ++ after) left right
        newLeft newRight step retained
      simpa only [List.append_assoc, List.cons_append] using next
termination_by structural inner

/-- Apply an actual local refinement to every occurrence of a finite ordered face list.

The callback receives each original face occurrence in order and returns its
own finite refinement. Each resulting sequence is spliced into the same
larger refinement before the traversal advances to the next original face;
the returned list is the concatenation of those actual ordered leaves.
-/
def Refinement.batch {original : CoordinateTriangle}
    (refineFace : (face : CoordinateTriangle) → Σ leaves, Refinement face leaves)
    (before after : List CoordinateTriangle) (faces : List CoordinateTriangle)
    (previous : Refinement original (before ++ faces ++ after)) :
    Σ leaves, Refinement original (before ++ leaves ++ after) :=
  match faces with
  | [] => ⟨[], by simpa only [List.append_assoc, List.nil_append] using previous⟩
  | face :: rest =>
      let selected : Refinement original (before ++ face :: (rest ++ after)) := by
        simpa only [List.append_assoc, List.cons_append] using previous
      let localWork := refineFace face
      let inserted := localWork.2.splice before (rest ++ after) selected
      let retained : Refinement original ((before ++ localWork.1) ++ rest ++ after) := by
        simpa only [List.append_assoc] using inserted
      let following := Refinement.batch refineFace (before ++ localWork.1) after rest retained
      ⟨localWork.1 ++ following.1, by simpa only [List.append_assoc] using following.2⟩
termination_by structural faces

/-- Cut one actual face at two retained points on the edges from its first corner.

The returned ordered refinement performs the first edge split, the second
edge split on its actual child, then cyclically presents two actual leaves.
Both parameters include endpoints and preserve degenerate occurrences.
-/
def Refinement.cutAtFirst {original : CoordinateTriangle} (before after : List CoordinateTriangle)
    (a b c firstCut lastCut : Canonical) (firstTime lastTime : Rational)
    (firstLower : 0 ≤ firstTime) (firstUpper : firstTime ≤ 1)
    (lastLower : 0 ≤ lastTime) (lastUpper : lastTime ≤ 1)
    (firstReading : Affine.affineCombination (1 - firstTime) (point a) firstTime (point b) = point firstCut)
    (lastReading : Affine.affineCombination (1 - lastTime) (point a) lastTime (point c) = point lastCut)
    (previous : Refinement original (before ++ (⟨a, b, c⟩ : CoordinateTriangle) :: after)) :
    Refinement original (before ++
      (⟨firstCut, c, lastCut⟩ : CoordinateTriangle) :: ⟨a, firstCut, lastCut⟩ :: ⟨firstCut, b, c⟩ :: after) := by
  have first : Refinement original (before ++
      (⟨a, firstCut, c⟩ : CoordinateTriangle) :: ⟨firstCut, b, c⟩ :: after) :=
    .insert before after ⟨a, b, c⟩ firstCut (.firstSecond firstTime firstLower firstUpper firstReading) previous
  have reverseReading :
      Affine.affineCombination (1 - (1 - lastTime)) (point c) (1 - lastTime) (point a) = point lastCut :=
    (reverse_point (point a) (point c) lastTime).symm.trans lastReading
  have reverseBounds := reverse_bounds lastTime lastLower lastUpper
  have second : Refinement original (before ++
      (⟨c, lastCut, firstCut⟩ : CoordinateTriangle) :: ⟨lastCut, a, firstCut⟩ ::
        ⟨firstCut, b, c⟩ :: after) :=
    .insert before (⟨firstCut, b, c⟩ :: after) ⟨a, firstCut, c⟩ lastCut
      (.thirdFirst (1 - lastTime) reverseBounds.1 reverseBounds.2 reverseReading) first
  have firstCycle : Refinement original (before ++
      (⟨firstCut, c, lastCut⟩ : CoordinateTriangle) :: ⟨lastCut, a, firstCut⟩ ::
        ⟨firstCut, b, c⟩ :: after) :=
    .cyclic before (⟨lastCut, a, firstCut⟩ :: ⟨firstCut, b, c⟩ :: after) c lastCut firstCut
      ⟨c, lastCut, firstCut⟩ ⟨firstCut, c, lastCut⟩ (.inl rfl) (.inr (.inr rfl)) second
  have secondCycle := Refinement.cyclic (before ++ [⟨firstCut, c, lastCut⟩]) (⟨firstCut, b, c⟩ :: after)
    lastCut a firstCut ⟨lastCut, a, firstCut⟩ ⟨a, firstCut, lastCut⟩ (.inl rfl) (.inr (.inl rfl))
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using firstCycle)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using secondCycle

/-- Every ordered local insertion and flip sequence covers exactly its original closed triangle.

The proof follows the same displayed occurrence, preserving the old prefix and
suffix and applying the actual child coverage or diagonal-crossing equivalence.
It makes no disjointness or conforming-edge assertion.
-/
theorem Refinement.cover {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (refinement : Refinement original faces) (query : Point Rational) :
    FaceContains original query ↔ ∃ face ∈ faces, FaceContains face query := by
  induction refinement with
  | original =>
      constructor
      · intro inside
        exact ⟨original, List.Mem.head _, inside⟩
      · intro ⟨face, member, inside⟩
        cases member with
        | head => exact inside
        | tail _ impossible => nomatch impossible
  | insert before after parent inserted position previous ih =>
      constructor
      · intro inside
        obtain ⟨face, member, faceInside⟩ := ih.mp inside
        rcases Membership.mem_append.mp member with beforeMember | remaining
        · exact ⟨face, Membership.mem_append.mpr (.inl beforeMember), faceInside⟩
        · rcases Membership.mem_cons.mp remaining with same | afterMember
          · subst face
            obtain ⟨child, childMember, childInside⟩ :=
              (children_cover parent inserted position query).mp faceInside
            exact ⟨child, Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl childMember))),
              childInside⟩
          · exact ⟨face, Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr afterMember))),
              faceInside⟩
      · intro ⟨face, member, faceInside⟩
        apply ih.mpr
        rcases Membership.mem_append.mp member with beforeMember | remaining
        · exact ⟨face, Membership.mem_append.mpr (.inl beforeMember), faceInside⟩
        · rcases Membership.mem_append.mp remaining with childMember | afterMember
          · have parentInside := (children_cover parent inserted position query).mpr ⟨face, childMember, faceInside⟩
            exact ⟨parent, Membership.mem_append.mpr (.inr (List.Mem.head _)), parentInside⟩
          · exact ⟨face, Membership.mem_append.mpr (.inr (List.Mem.tail _ afterMember)), faceInside⟩
  | cyclic before after a b c old new first second previous ih =>
      exact ih.trans (replaceOne_cover before after old new query ((first.cover query).trans (second.cover query).symm))
  | flip before between after left right newLeft newRight step previous ih =>
      exact ih.trans (replacePair_cover before between after left right newLeft newRight query
        (diagonalPair_cover step.first step.second step.newFirst step.newSecond step.crossing query))

/-- A predicate is closed under nonnegative barycentric combinations of three of its points. -/
abbrev TriangleClosed (predicate : Point Rational → Prop) : Prop :=
  ∀ a b c query, predicate a → predicate b → predicate c →
    LiesOnTriangle query a b c → predicate query

/-- A barycentric member retains a common lower coordinate bound. -/
private theorem coordinate_lower (coordinate : Point Rational → Rational)
    (linear : ∀ u a v b w c,
      coordinate (Affine.affineCombinationThree u a v b w c) =
        u * coordinate a + v * coordinate b + w * coordinate c)
    (lower : Rational) (a b c query : Point Rational) (inside : LiesOnTriangle query a b c)
    (first : lower ≤ coordinate a) (second : lower ≤ coordinate b) (third : lower ≤ coordinate c) :
    lower ≤ coordinate query := by
  obtain ⟨u, v, w, hu, hv, hw, normalized, reading⟩ := inside
  have value : coordinate query = u * coordinate a + v * coordinate b + w * coordinate c :=
    (congrArg coordinate reading.symm).trans (linear u a v b w c)
  have nonnegative : 0 ≤ u * (coordinate a - lower) + v * (coordinate b - lower) +
      w * (coordinate c - lower) :=
    Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct hu (Arithmetic.sub_nonneg_direct first))
        (Arithmetic.mul_nonneg_direct hv (Arithmetic.sub_nonneg_direct second)))
      (Arithmetic.mul_nonneg_direct hw (Arithmetic.sub_nonneg_direct third))
  apply Arithmetic.le_of_sub_nonneg_direct
  apply nonnegative.trans_eq
  calc
    _ = (u * coordinate a + v * coordinate b + w * coordinate c) - (u + v + w) * lower := by ring1
    _ = coordinate query - lower := by rw [normalized, ← value]; ring1

/-- A barycentric member retains a common upper coordinate bound. -/
private theorem coordinate_upper (coordinate : Point Rational → Rational)
    (linear : ∀ u a v b w c,
      coordinate (Affine.affineCombinationThree u a v b w c) =
        u * coordinate a + v * coordinate b + w * coordinate c)
    (upper : Rational) (a b c query : Point Rational) (inside : LiesOnTriangle query a b c)
    (first : coordinate a ≤ upper) (second : coordinate b ≤ upper) (third : coordinate c ≤ upper) :
    coordinate query ≤ upper := by
  obtain ⟨u, v, w, hu, hv, hw, normalized, reading⟩ := inside
  have value : coordinate query = u * coordinate a + v * coordinate b + w * coordinate c :=
    (congrArg coordinate reading.symm).trans (linear u a v b w c)
  have nonnegative : 0 ≤ u * (upper - coordinate a) + v * (upper - coordinate b) +
      w * (upper - coordinate c) :=
    Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct hu (Arithmetic.sub_nonneg_direct first))
        (Arithmetic.mul_nonneg_direct hv (Arithmetic.sub_nonneg_direct second)))
      (Arithmetic.mul_nonneg_direct hw (Arithmetic.sub_nonneg_direct third))
  apply Arithmetic.le_of_sub_nonneg_direct
  apply nonnegative.trans_eq
  calc
    _ = (u + v + w) * upper - (u * coordinate a + v * coordinate b + w * coordinate c) := by ring1
    _ = upper - coordinate query := by rw [normalized, ← value]; ring1

/-- A barycentric member retains a common lower and upper coordinate bound. -/
private theorem coordinate_bounds (coordinate : Point Rational → Rational)
    (linear : ∀ u a v b w c,
      coordinate (Affine.affineCombinationThree u a v b w c) =
        u * coordinate a + v * coordinate b + w * coordinate c)
    (lower upper : Rational) (a b c query : Point Rational)
    (inside : LiesOnTriangle query a b c)
    (first : lower ≤ coordinate a ∧ coordinate a ≤ upper)
    (second : lower ≤ coordinate b ∧ coordinate b ≤ upper)
    (third : lower ≤ coordinate c ∧ coordinate c ≤ upper) :
    lower ≤ coordinate query ∧ coordinate query ≤ upper :=
  ⟨coordinate_lower coordinate linear lower a b c query inside first.1 second.1 third.1,
    coordinate_upper coordinate linear upper a b c query inside first.2 second.2 third.2⟩

/-- Membership in the same closed rational box is closed under triangle containment. -/
theorem box_triangleClosed (box : Box) : TriangleClosed (fun p => box.Contains (CoordinateFan.coordinate p)) := by
  intro a b c query first second third inside
  have xs := coordinate_bounds Point.x (by intro u a v b w c; rfl) box.xLower box.xUpper
    a b c query inside ⟨first.1, first.2.1⟩ ⟨second.1, second.2.1⟩ ⟨third.1, third.2.1⟩
  have ys := coordinate_bounds Point.y (by intro u a v b w c; rfl) box.yLower box.yUpper
    a b c query inside ⟨first.2.2.1, first.2.2.2⟩ ⟨second.2.2.1, second.2.2.2⟩
      ⟨third.2.2.1, third.2.2.2⟩
  exact ⟨xs.1, xs.2, ys.1, ys.2⟩

/-- A selected affine half-plane is closed under barycentric triangle containment. -/
theorem half_triangleClosed (positive : Bool) (first last : Canonical) :
    TriangleClosed (fun p => 0 ≤ AffineCut.reading positive first last (CoordinateFan.coordinate p)) := by
  intro a b c query firstBound secondBound thirdBound inside
  obtain ⟨u, v, w, hu, hv, hw, normalized, reading⟩ := inside
  have affine : AffineCut.reading positive first last (CoordinateFan.coordinate query) =
      u * AffineCut.reading positive first last (CoordinateFan.coordinate a) +
      v * AffineCut.reading positive first last (CoordinateFan.coordinate b) +
      w * AffineCut.reading positive first last (CoordinateFan.coordinate c) := by
    rw [← reading]
    exact AffineCut.reading_affineCombinationThree positive first last
      (CoordinateFan.coordinate a) (CoordinateFan.coordinate b) (CoordinateFan.coordinate c) u v w normalized
  rw [affine]
  exact Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct hu firstBound)
      (Arithmetic.mul_nonneg_direct hv secondBound)) (Arithmetic.mul_nonneg_direct hw thirdBound)

/-- A face with all three vertices beyond one actual box side misses the strict box.

Each alternative retains the original face vertices and the corresponding
box endpoint. Boundary ties and degenerate faces remain covered.
-/
theorem separated_exterior (box : Box) (face : CoordinateTriangle)
    (separated : (face.first.re ≤ box.xLower ∧ face.second.re ≤ box.xLower ∧ face.third.re ≤ box.xLower) ∨
      (box.xUpper ≤ face.first.re ∧ box.xUpper ≤ face.second.re ∧ box.xUpper ≤ face.third.re) ∨
      (face.first.im ≤ box.yLower ∧ face.second.im ≤ box.yLower ∧ face.third.im ≤ box.yLower) ∨
      (box.yUpper ≤ face.first.im ∧ box.yUpper ≤ face.second.im ∧ box.yUpper ≤ face.third.im))
    (query : Canonical) (strict : box.StrictContains query) : ¬ FaceContains face (point query) := by
  intro inside
  rcases separated with left | right | bottom | top
  · have bound := coordinate_upper Point.x (by intro u a v b w c; rfl) box.xLower
      (point face.first) (point face.second) (point face.third) (point query) inside left.1 left.2.1 left.2.2
    exact strict.1.not_ge bound
  · have bound := coordinate_lower Point.x (by intro u a v b w c; rfl) box.xUpper
      (point face.first) (point face.second) (point face.third) (point query) inside right.1 right.2.1 right.2.2
    exact strict.2.1.not_ge bound
  · have bound := coordinate_upper Point.y (by intro u a v b w c; rfl) box.yLower
      (point face.first) (point face.second) (point face.third) (point query) inside bottom.1 bottom.2.1 bottom.2.2
    exact strict.2.2.1.not_ge bound
  · have bound := coordinate_lower Point.y (by intro u a v b w c; rfl) box.yUpper
      (point face.first) (point face.second) (point face.third) (point query) inside top.1 top.2.1 top.2.2
    exact strict.2.2.2.not_ge bound

/-- Every leaf vertex of a refinement retains any triangle-closed property of the original vertices.

The proof uses the actual leaf's membership and the original closed-coverage
equivalence. Coincident vertices and degenerate leaves require no separate case.
-/
theorem Refinement.preserves {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (refinement : Refinement original faces) (predicate : Point Rational → Prop)
    (closed : TriangleClosed predicate)
    (initial : predicate (point original.first) ∧ predicate (point original.second) ∧
      predicate (point original.third)) :
    ∀ face ∈ faces, predicate (point face.first) ∧ predicate (point face.second) ∧
      predicate (point face.third) := by
  intro face member
  have vertices := vertices_inside (point face.first) (point face.second) (point face.third)
  have first := (refinement.cover (point face.first)).mpr ⟨face, member, vertices.1⟩
  have second := (refinement.cover (point face.second)).mpr ⟨face, member, vertices.2.1⟩
  have third := (refinement.cover (point face.third)).mpr ⟨face, member, vertices.2.2⟩
  exact ⟨closed _ _ _ _ initial.1 initial.2.1 initial.2.2 first,
    closed _ _ _ _ initial.1 initial.2.1 initial.2.2 second,
    closed _ _ _ _ initial.1 initial.2.1 initial.2.2 third⟩

/-- Every ordered local insertion and flip sequence preserves its original signed coordinate area.

The proof changes only the selected occurrence at each step. It uses the
same ordered children and diagonal-pair identity, including degenerate
edge children, without assuming a conforming global mesh.
-/
theorem Refinement.area {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (refinement : Refinement original faces) :
    CoordinateFan.areaSum faces = coordinateTriangleArea original.first original.second original.third := by
  induction refinement with
  | original =>
      change coordinateTriangleArea original.first original.second original.third + 0 = _
      ring1
  | insert before after parent inserted position previous ih =>
      have joined : CoordinateFan.areaSum (children parent inserted position ++ after) =
          CoordinateFan.areaSum (children parent inserted position) + CoordinateFan.areaSum after := by
        cases position <;>
          simp only [-eq_self, -iff_self, children, List.cons_append, List.nil_append, CoordinateFan.areaSum] <;> ring1
      have same : CoordinateFan.areaSum (before ++ parent :: after) =
          CoordinateFan.areaSum (before ++ (children parent inserted position ++ after)) := by
        clear previous ih
        induction before with
        | nil =>
            change coordinateTriangleArea parent.first parent.second parent.third + CoordinateFan.areaSum after =
              CoordinateFan.areaSum (children parent inserted position ++ after)
            rw [joined, children_area]
        | cons face rest retained =>
            change coordinateTriangleArea face.first face.second face.third +
              CoordinateFan.areaSum (rest ++ parent :: after) =
              coordinateTriangleArea face.first face.second face.third +
                CoordinateFan.areaSum (rest ++ (children parent inserted position ++ after))
            rw [retained]
      exact same.symm.trans ih
  | cyclic before after a b c old new first second previous ih =>
      exact (replaceOne_area before after old new (first.area.trans second.area.symm)).symm.trans ih
  | flip before between after left right newLeft newRight step previous ih =>
      have same := replacePair_area before between after left right newLeft newRight
        (diagonalPair_area step.first step.second step.newFirst step.newSecond)
      exact same.symm.trans ih

set_option genInjectivity false in
/-- A selected original face occurrence with the exact executable weights of the query.

The prefix and suffix retain the selected occurrence's position in the same
ordered face list. The weights certify membership at that face's actual
coordinate vertices and can be consumed without rerunning the decision.
-/
structure Location (query : Canonical) (faces : List CoordinateTriangle) where
  /-- Original occurrences before the selected face. -/
  before : List CoordinateTriangle
  /-- The selected original face occurrence. -/
  parent : CoordinateTriangle
  /-- Original occurrences after the selected face. -/
  after : List CoordinateTriangle
  /-- The three pieces reproduce the same original ordered list. -/
  split_eq : faces = before ++ parent :: after
  /-- The query's retained executable barycentric weights at the selected face. -/
  weights : LiesOnTriangle.Weights (point query) (point parent.first) (point parent.second) (point parent.third)

constructive_injectivity Location

/-- Select the first containing original occurrence and retain its actual barycentric weights.

The recursion tests the displayed finite list in order. The supplied closed
coverage proof only rules out the exhausted or rejected branches; each
numerical membership decision is computed once and the selected weights are
retained in the resulting location.
-/
def locate (query : Canonical) : (faces : List CoordinateTriangle) →
    (∃ face ∈ faces, FaceContains face (point query)) → Location query faces
  | [], found => (show False from by
      obtain ⟨face, member, inside⟩ := found
      exact List.not_mem_nil member).elim
  | face :: rest, found =>
      match LiesOnTriangle.decideMembership (point query)
          (point face.first) (point face.second) (point face.third) with
      | .inside weights => ⟨[], face, rest, rfl, weights⟩
      | .outside reject =>
          let tailFound : ∃ other ∈ rest, FaceContains other (point query) := by
            obtain ⟨other, member, inside⟩ := found
            cases member with
            | head => exact (reject inside).elim
            | tail _ member => exact ⟨other, member, inside⟩
          let selected := locate query rest tailFound
          ⟨face :: selected.before, selected.parent, selected.after,
            congrArg (List.cons face) selected.split_eq, selected.weights⟩

set_option genInjectivity false in
/-- A point insertion prepared against the same previous ordered refinement.

The cached location keeps the chosen original occurrence and its computed
weights. The position is exactly the classification of those same weights;
the previous refinement remains the nominal parent of the prepared step.
-/
structure PointInsertion {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (previous : Refinement original faces) (target : Canonical) where
  /-- The selected face occurrence and its retained query weights. -/
  location : Location target faces
  /-- The bounded edge or strict interior position at the same selected face. -/
  position : Insertion (point target) (point location.parent.first)
    (point location.parent.second) (point location.parent.third)
  /-- The position consumes precisely the cached weights of the selected occurrence. -/
  position_eq : position = insertion location.weights
  /-- The new refinement is cached against the same original previous refinement. -/
  refinement : Refinement original
    (location.before ++ (children location.parent target position ++ location.after))
  /-- The cached refinement is the actual local insertion using the retained position. -/
  refinement_eq : refinement = .insert location.before location.after location.parent target position
    (location.split_eq ▸ previous)

constructive_injectivity PointInsertion

/-- Prepare one actual point insertion inside the original triangle.

The previous refinement supplies finite leaf coverage. Search chooses the
first containing original leaf, caches its weights, and classifies those same
weights once. Boundary points and degenerate leaf occurrences are admitted.
-/
def preparePoint {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (previous : Refinement original faces) (target : Canonical)
    (inside : FaceContains original (point target)) : PointInsertion previous target :=
  let selected := locate target faces ((previous.cover (point target)).mp inside)
  let position := insertion selected.weights
  let next : Refinement original
      (selected.before ++ (children selected.parent target position ++ selected.after)) :=
    .insert selected.before selected.after selected.parent target position (selected.split_eq ▸ previous)
  ⟨selected, position, rfl, next, rfl⟩

namespace PointInsertion

variable {original : CoordinateTriangle} {faces : List CoordinateTriangle}
  {previous : Refinement original faces} {target : Canonical}

/-- Read the new ordered face list from the same cached selected occurrence and position. -/
@[expose] def leaves (prepared : PointInsertion previous target) : List CoordinateTriangle :=
  prepared.location.before ++
    (children prepared.location.parent target prepared.position ++ prepared.location.after)

end PointInsertion

set_option genInjectivity false in
/-- The four dependent original-box corner insertions and their cached intermediate refinements.

Each successive insertion is indexed by the previous step's retained
refinement. The four targets are the same original box corners in cyclic
side-start order; no separate coordinate copies or replacement box are made.
-/
structure CornerInsertions (parent : CoordinateTriangle) (box : Box) where
  /-- The first box-corner insertion into the original triangle. -/
  first : PointInsertion (.original : Refinement parent [parent]) (Corners.sideStart box 0)
  /-- The second box-corner insertion into the first step's refinement. -/
  second : PointInsertion first.refinement (Corners.sideStart box 1)
  /-- The third box-corner insertion into the second step's refinement. -/
  third : PointInsertion second.refinement (Corners.sideStart box 2)
  /-- The fourth box-corner insertion into the third step's refinement. -/
  fourth : PointInsertion third.refinement (Corners.sideStart box 3)

/-- Insert all four corners of the same box in their original cyclic order.

Each corner membership refers to the same original triangle. Each step
selects its actual current leaf and reuses its cached weights and refinement
when constructing the next step, including boundary and coincidence cases.
-/
def insertCorners (parent : CoordinateTriangle) (box : Box)
    (inside : ∀ i : Fin 4, LiesOnTriangle (point (Corners.sideStart box i))
      (point parent.first) (point parent.second) (point parent.third)) : CornerInsertions parent box :=
  let first := preparePoint (.original : Refinement parent [parent]) (Corners.sideStart box 0) (inside 0)
  let second := preparePoint first.refinement (Corners.sideStart box 1) (inside 1)
  let third := preparePoint second.refinement (Corners.sideStart box 2) (inside 2)
  let fourth := preparePoint third.refinement (Corners.sideStart box 3) (inside 3)
  ⟨first, second, third, fourth⟩

namespace CornerInsertions

variable {parent : CoordinateTriangle} {box : Box}

/-- Read the final ordered leaves of the same four cached corner steps. -/
@[expose] def leaves (work : CornerInsertions parent box) : List CoordinateTriangle := work.fourth.leaves

/-- Read the final cached refinement descended from the same original triangle. -/
def refinement (work : CornerInsertions parent box) : Refinement parent work.leaves := work.fourth.refinement

end CornerInsertions

/-- One of the three literal coordinate occurrences of an oriented face. -/
abbrev VertexAt (face : CoordinateTriangle) (vertex : Canonical) : Prop :=
  face.first = vertex ∨ face.second = vertex ∨ face.third = vertex

/-- A literal coordinate occurs at a vertex of an original ordered face occurrence. -/
abbrev HasVertex (faces : List CoordinateTriangle) (vertex : Canonical) : Prop :=
  ∃ face ∈ faces, VertexAt face vertex

/-- Each original parent vertex and the inserted coordinate occur in the ordered local children. -/
theorem children_vertices (parent : CoordinateTriangle) (inserted : Canonical)
    (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third)) :
    HasVertex (children parent inserted position) parent.first ∧
      HasVertex (children parent inserted position) parent.second ∧
      HasVertex (children parent inserted position) parent.third ∧
      HasVertex (children parent inserted position) inserted := by
  cases position with
  | secondThird time lower upper reading =>
      exact ⟨⟨_, List.Mem.head _, .inr (.inr rfl)⟩, ⟨_, List.Mem.head _, .inl rfl⟩,
        ⟨_, List.Mem.tail _ (List.Mem.head _), .inr (.inl rfl)⟩, ⟨_, List.Mem.head _, .inr (.inl rfl)⟩⟩
  | thirdFirst time lower upper reading =>
      exact ⟨⟨_, List.Mem.tail _ (List.Mem.head _), .inr (.inl rfl)⟩,
        ⟨_, List.Mem.head _, .inr (.inr rfl)⟩, ⟨_, List.Mem.head _, .inl rfl⟩,
        ⟨_, List.Mem.head _, .inr (.inl rfl)⟩⟩
  | firstSecond time lower upper reading =>
      exact ⟨⟨_, List.Mem.head _, .inl rfl⟩, ⟨_, List.Mem.tail _ (List.Mem.head _), .inr (.inl rfl)⟩,
        ⟨_, List.Mem.head _, .inr (.inr rfl)⟩, ⟨_, List.Mem.head _, .inr (.inl rfl)⟩⟩
  | interior value reading =>
      exact ⟨⟨_, List.Mem.head _, .inl rfl⟩, ⟨_, List.Mem.head _, .inr (.inl rfl)⟩,
        ⟨_, List.Mem.tail _ (List.Mem.head _), .inr (.inl rfl)⟩,
        ⟨_, List.Mem.head _, .inr (.inr rfl)⟩⟩

/-- A cyclic presentation retains exactly the same literal coordinate vertices. -/
theorem CyclicFace.vertex {face : CoordinateTriangle} {a b c vertex : Canonical}
    (cycle : CyclicFace face a b c) : VertexAt face vertex ↔ (a = vertex ∨ b = vertex ∨ c = vertex) := by
  rcases cycle with same | same | same
  · cases same
    exact Iff.rfl
  · cases same
    constructor
    · intro h
      rcases h with b | c | a
      · exact .inr (.inl b)
      · exact .inr (.inr c)
      · exact .inl a
    · intro h
      rcases h with a | b | c
      · exact .inr (.inr a)
      · exact .inl b
      · exact .inr (.inl c)
  · cases same
    constructor
    · intro h
      rcases h with c | a | b
      · exact .inr (.inr c)
      · exact .inl a
      · exact .inr (.inl b)
    · intro h
      rcases h with a | b | c
      · exact .inr (.inl a)
      · exact .inr (.inr b)
      · exact .inl c

/-- Replace one occurrence while retaining a selected literal vertex. -/
private theorem replaceOne_vertex (before after replacement : List CoordinateTriangle)
    (old : CoordinateTriangle) (vertex : Canonical)
    (transfer : VertexAt old vertex → HasVertex replacement vertex)
    (initial : HasVertex (before ++ old :: after) vertex) :
    HasVertex (before ++ (replacement ++ after)) vertex := by
  obtain ⟨face, member, atFace⟩ := initial
  rcases Membership.mem_append.mp member with inBefore | remaining
  · exact ⟨face, Membership.mem_append.mpr (.inl inBefore), atFace⟩
  · rcases Membership.mem_cons.mp remaining with same | inAfter
    · subst face
      obtain ⟨child, childMember, atChild⟩ := transfer atFace
      exact ⟨child, Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl childMember))), atChild⟩
    · exact ⟨face, Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr inAfter))), atFace⟩

/-- Every local step retains the original triangle's literal coordinate vertices. -/
theorem Refinement.vertices {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (work : Refinement original faces) (vertex : Canonical) (initial : VertexAt original vertex) :
    HasVertex faces vertex := by
  induction work with
  | original => exact ⟨original, List.Mem.head _, initial⟩
  | insert before after parent inserted position previous ih =>
      apply replaceOne_vertex before after (children parent inserted position) parent vertex _ ih
      intro atParent
      have retained := children_vertices parent inserted position
      rcases atParent with first | second | third
      · rw [← first]; exact retained.1
      · rw [← second]; exact retained.2.1
      · rw [← third]; exact retained.2.2.1
  | cyclic before after a b c old new first second previous ih =>
      have preserved : HasVertex (before ++ ([new] ++ after)) vertex := by
        apply replaceOne_vertex before after [new] old vertex _ ih
        intro atOld
        exact ⟨new, List.Mem.head _, second.vertex.mpr (first.vertex.mp atOld)⟩
      simpa only [List.cons_append, List.nil_append] using preserved
  | flip before between after left right newLeft newRight step previous ih =>
      rcases step with ⟨a, b, c, d, first, second, newFirst, newSecond, _⟩
      have atA : HasVertex (before ++ (newLeft :: (between ++ newRight :: after))) a :=
        ⟨newLeft, Membership.mem_append.mpr (.inr (List.Mem.head _)), newFirst.vertex.mpr (.inl rfl)⟩
      have atB : HasVertex (before ++ (newLeft :: (between ++ newRight :: after))) b :=
        ⟨newLeft, Membership.mem_append.mpr (.inr (List.Mem.head _)), newFirst.vertex.mpr (.inr (.inl rfl))⟩
      have atC : HasVertex (before ++ (newLeft :: (between ++ newRight :: after))) c :=
        ⟨newRight, Membership.mem_append.mpr (.inr (List.Mem.tail _
          (Membership.mem_append.mpr (.inr (List.Mem.head _))))), newSecond.vertex.mpr (.inr (.inl rfl))⟩
      have atD : HasVertex (before ++ (newLeft :: (between ++ newRight :: after))) d :=
        ⟨newLeft, Membership.mem_append.mpr (.inr (List.Mem.head _)), newFirst.vertex.mpr (.inr (.inr rfl))⟩
      obtain ⟨face, member, atFace⟩ := ih
      rcases Membership.mem_append.mp member with inBefore | remaining
      · exact ⟨face, Membership.mem_append.mpr (.inl inBefore), atFace⟩
      · rcases Membership.mem_cons.mp remaining with same | remaining
        · subst face
          rcases first.vertex.mp atFace with ha | hb | hc
          · rw [← ha]; exact atA
          · rw [← hb]; exact atB
          · rw [← hc]; exact atC
        · rcases Membership.mem_append.mp remaining with inBetween | remaining
          · exact ⟨face, Membership.mem_append.mpr (.inr (List.Mem.tail _
              (Membership.mem_append.mpr (.inl inBetween)))), atFace⟩
          · rcases Membership.mem_cons.mp remaining with same | inAfter
            · subst face
              rcases second.vertex.mp atFace with ha | hc | hd
              · rw [← ha]; exact atA
              · rw [← hc]; exact atC
              · rw [← hd]; exact atD
            · exact ⟨face, Membership.mem_append.mpr (.inr (List.Mem.tail _
                (Membership.mem_append.mpr (.inr (List.Mem.tail _ inAfter))))), atFace⟩

namespace PointInsertion

variable {original : CoordinateTriangle} {faces : List CoordinateTriangle}
  {previous : Refinement original faces} {target : Canonical}

/-- The inserted target occurs in the new ordered child list. -/
theorem inserted (prepared : PointInsertion previous target) : HasVertex prepared.leaves target := by
  obtain ⟨face, member, vertex⟩ := (children_vertices prepared.location.parent target prepared.position).2.2.2
  exact ⟨face, Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl member))), vertex⟩

/-- Every original vertex occurrence remains present after this actual local insertion. -/
theorem preserves (prepared : PointInsertion previous target) (vertex : Canonical)
    (originalVertex : HasVertex faces vertex) : HasVertex prepared.leaves vertex := by
  obtain ⟨face, member, faceVertex⟩ := originalVertex
  rw [prepared.location.split_eq] at member
  rcases Membership.mem_append.mp member with before | remaining
  · exact ⟨face, Membership.mem_append.mpr (.inl before), faceVertex⟩
  · rcases Membership.mem_cons.mp remaining with same | after
    · subst face
      have retained := children_vertices prepared.location.parent target prepared.position
      rcases faceVertex with first | second | third
      · rw [← first]
        obtain ⟨child, childMember, childVertex⟩ := retained.1
        exact ⟨child, Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl childMember))), childVertex⟩
      · rw [← second]
        obtain ⟨child, childMember, childVertex⟩ := retained.2.1
        exact ⟨child, Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl childMember))), childVertex⟩
      · rw [← third]
        obtain ⟨child, childMember, childVertex⟩ := retained.2.2.1
        exact ⟨child, Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl childMember))), childVertex⟩
    · exact ⟨face, Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr after))), faceVertex⟩

end PointInsertion

namespace CornerInsertions

variable {parent : CoordinateTriangle} {box : Box}

/-- All four original box-corner coordinates remain vertices of the final ordered leaves. -/
theorem corners (work : CornerInsertions parent box) :
    ∀ index : Fin 4, HasVertex work.leaves (Corners.sideStart box index) := by
  intro index
  refine Fin.cases ?_ (fun first => Fin.cases ?_ (fun second =>
    Fin.cases ?_ (fun third => Fin.cases ?_ (fun empty => Fin.elim0 empty) third) second) first) index
  · exact work.fourth.preserves _ (work.third.preserves _ (work.second.preserves _ work.first.inserted))
  · exact work.fourth.preserves _ (work.third.preserves _ work.second.inserted)
  · exact work.fourth.preserves _ work.third.inserted
  · exact work.fourth.inserted

end CornerInsertions

/-- Every child of a local insertion retains its actual inserted coordinate as a vertex. -/
theorem children_inserted (parent : CoordinateTriangle) (inserted : Canonical)
    (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third)) :
    ∀ child ∈ children parent inserted position, VertexAt child inserted := by
  cases position with
  | secondThird time lower upper reading =>
      intro child member
      cases member with
      | head => exact .inr (.inl rfl)
      | tail _ member =>
          cases member with
          | head => exact .inl rfl
          | tail _ impossible => nomatch impossible
  | thirdFirst time lower upper reading =>
      intro child member
      cases member with
      | head => exact .inr (.inl rfl)
      | tail _ member =>
          cases member with
          | head => exact .inl rfl
          | tail _ impossible => nomatch impossible
  | firstSecond time lower upper reading =>
      intro child member
      cases member with
      | head => exact .inr (.inl rfl)
      | tail _ member =>
          cases member with
          | head => exact .inl rfl
          | tail _ impossible => nomatch impossible
  | interior value reading =>
      intro child member
      cases member with
      | head => exact .inr (.inr rfl)
      | tail _ member =>
          cases member with
          | head => exact .inr (.inr rfl)
          | tail _ member =>
              cases member with
              | head => exact .inr (.inr rfl)
              | tail _ impossible => nomatch impossible

/-- Refine an original face at the target exactly when the retained membership decision accepts it. -/
def pointSweepFace (target : Canonical) (parent : CoordinateTriangle)
    (decision : LiesOnTriangle.Decision (point target)
      (point parent.first) (point parent.second) (point parent.third)) :
    Σ leaves, Refinement parent leaves :=
  match decision with
  | .outside _ => ⟨[parent], .original⟩
  | .inside weights =>
      let position := insertion weights
      ⟨children parent target position, by
        simpa only [List.nil_append, List.append_nil] using
          (Refinement.insert [] [] parent target position .original)⟩

set_option genInjectivity false in
/-- Ordered per-occurrence membership decisions and the same cached local point refinements.

The decision for each actual input face is retained together with the local
refinement built from it, and the tail remains indexed by the original face
list. Repeated face occurrences are processed separately.
-/
inductive PointSweep (target : Canonical) : List CoordinateTriangle → Type where
  /-- An empty original list has no point-insertion work. -/
  | nil : PointSweep target []
  /-- Retain one original decision, its computed refinement, and the remaining work. -/
  | cons {face : CoordinateTriangle} {rest : List CoordinateTriangle}
      (decision : LiesOnTriangle.Decision (point target) (point face.first) (point face.second) (point face.third))
      (localWork : {value : Σ leaves, Refinement face leaves // value = pointSweepFace target face decision})
      (tail : PointSweep target rest) : PointSweep target (face :: rest)

constructive_injectivity PointSweep

/-- Compute the original membership decision once for each ordered face occurrence. -/
def PointSweep.build (target : Canonical) : (faces : List CoordinateTriangle) → PointSweep target faces
  | [] => .nil
  | face :: rest =>
      let decision := LiesOnTriangle.decideMembership (point target)
        (point face.first) (point face.second) (point face.third)
      let localWork := pointSweepFace target face decision
      .cons decision ⟨localWork, rfl⟩ (PointSweep.build target rest)

/-- Read the original order of the cached local sweep leaves. -/
def PointSweep.leaves {target : Canonical} {faces : List CoordinateTriangle} :
    PointSweep target faces → List CoordinateTriangle
  | .nil => []
  | .cons _ localWork tail => localWork.val.1 ++ tail.leaves

/-- Every final sweep face containing the same target has that coordinate as an actual vertex.

Rejected faces retain their original no-containment certificate. Accepted
faces are precisely the ordered children of their retained insertion; the
claim includes boundary ties and degenerate child occurrences.
-/
theorem PointSweep.saturated {target : Canonical} {faces : List CoordinateTriangle}
    (work : PointSweep target faces) : ∀ face ∈ work.leaves,
      FaceContains face (point target) → VertexAt face target := by
  induction work with
  | nil =>
      intro face member
      nomatch member
  | @cons parent rest decision localWork tail ih =>
      intro face member inside
      change face ∈ localWork.val.1 ++ tail.leaves at member
      rcases Membership.mem_append.mp member with localMember | tailMember
      · have same := congrArg (fun value : Σ leaves, Refinement parent leaves => value.1) localWork.property
        rw [same] at localMember
        cases decision with
        | outside reject =>
            change face ∈ [parent] at localMember
            cases localMember with
            | head => exact (reject inside).elim
            | tail _ impossible => nomatch impossible
        | inside weights =>
            change face ∈ children parent target (insertion weights) at localMember
            exact children_inserted parent target (insertion weights) face localMember
      · exact ih face tailMember inside

/-- Splice the cached sweep refinements into the original ordered refinement. -/
def PointSweep.refine {target : Canonical} {faces : List CoordinateTriangle}
    (work : PointSweep target faces) {original : CoordinateTriangle}
    (before after : List CoordinateTriangle)
    (previous : Refinement original (before ++ faces ++ after)) :
    Refinement original (before ++ work.leaves ++ after) :=
  match work with
  | .nil => by simpa only [PointSweep.leaves, List.nil_append] using previous
  | @PointSweep.cons _ face rest decision localWork tail => by
      have selected : Refinement original (before ++ face :: (rest ++ after)) := by
        simpa only [List.append_assoc, List.cons_append] using previous
      have inserted := localWork.val.2.splice before (rest ++ after) selected
      have retained : Refinement original ((before ++ localWork.val.1) ++ rest ++ after) := by
        simpa only [List.append_assoc] using inserted
      have following := PointSweep.refine tail (before ++ localWork.val.1) after retained
      simpa only [PointSweep.leaves, List.append_assoc] using following
termination_by structural work

/-- The two actual edge children have the original signed coordinate area times their bounded fractions. -/
theorem edge_signed_factors (a b c inserted : Canonical) (time : Rational)
    (reading : Affine.affineCombination (1 - time) (point a) time (point b) = point inserted) :
    coordinateTriangleArea a inserted c = time * coordinateTriangleArea a b c ∧
      coordinateTriangleArea inserted b c = (1 - time) * coordinateTriangleArea a b c := by
  have horizontal := congrArg Point.x reading
  have vertical := congrArg Point.y reading
  change (1 - time) * a.re + time * b.re = inserted.re at horizontal
  change (1 - time) * a.im + time * b.im = inserted.im at vertical
  dsimp only [coordinateTriangleArea]
  rw [← horizontal, ← vertical]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  exact ⟨by ring1, by ring1⟩

/-- Division by two preserves a retained scalar factor. -/
private theorem half_factor (first last factor : Rational) (same : first = factor * last) :
    first / 2 = factor * (last / 2) := by
  rw [same]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Coordinate signed area is half the corresponding plane determinant. -/
theorem signed_determinant (a b c : Canonical) :
    coordinateTriangleArea a b c =
      positionDeterminant (displacement (point a) (point b)) (displacement (point a) (point c)) / 2 := by
  dsimp only [coordinateTriangleArea, displacement, positionDeterminant, point]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The three actual star children have the original signed area times their opposite weights. -/
theorem star_signed_factors (a b c inserted : Canonical)
    (value : InteriorPoint (point a) (point b) (point c)) (reading : value.point = point inserted) :
    coordinateTriangleArea a b inserted = value.thirdWeight * coordinateTriangleArea a b c ∧
    coordinateTriangleArea b c inserted = value.firstWeight * coordinateTriangleArea a b c ∧
    coordinateTriangleArea c a inserted = value.secondWeight * coordinateTriangleArea a b c := by
  have first := value.first_area
  have second := value.second_area
  have third := value.third_area
  rw [reading] at first second third
  constructor
  · rw [signed_determinant a b inserted, signed_determinant a b c]
    exact half_factor _ _ _ first
  constructor
  · rw [signed_determinant b c inserted, signed_determinant a b c]
    exact half_factor _ _ _ second
  · rw [signed_determinant c a inserted, signed_determinant a b c]
    exact half_factor _ _ _ third

/-- Every actual insertion child has a nonnegative signed-area factor of its parent.

The edge factors are the retained bounded fraction and its complement; the
star factors are the retained positive barycentric weights. Zero-area and
negative parent faces are included without changing their orientation.
-/
theorem children_factor (parent : CoordinateTriangle) (inserted : Canonical)
    (position : Insertion (point inserted) (point parent.first) (point parent.second) (point parent.third))
    (face : CoordinateTriangle) (member : face ∈ children parent inserted position) :
    ∃ factor : Rational, 0 ≤ factor ∧
      coordinateTriangleArea face.first face.second face.third =
        factor * coordinateTriangleArea parent.first parent.second parent.third := by
  cases position with
  | secondThird time lower upper reading =>
      change face ∈ ([⟨parent.second, inserted, parent.first⟩,
        ⟨inserted, parent.third, parent.first⟩] : List CoordinateTriangle) at member
      have factors := edge_signed_factors parent.second parent.third parent.first inserted time reading
      rw [coordinateTriangleArea_cyclic parent.first parent.second parent.third] at factors
      cases member with
      | head => exact ⟨time, lower, factors.1⟩
      | tail _ member =>
          cases member with
          | head => exact ⟨1 - time, Arithmetic.sub_nonneg_direct upper, factors.2⟩
          | tail _ impossible => nomatch impossible
  | thirdFirst time lower upper reading =>
      change face ∈ ([⟨parent.third, inserted, parent.second⟩,
        ⟨inserted, parent.first, parent.second⟩] : List CoordinateTriangle) at member
      have factors := edge_signed_factors parent.third parent.first parent.second inserted time reading
      rw [← coordinateTriangleArea_cyclic parent.third parent.first parent.second] at factors
      cases member with
      | head => exact ⟨time, lower, factors.1⟩
      | tail _ member =>
          cases member with
          | head => exact ⟨1 - time, Arithmetic.sub_nonneg_direct upper, factors.2⟩
          | tail _ impossible => nomatch impossible
  | firstSecond time lower upper reading =>
      change face ∈ ([⟨parent.first, inserted, parent.third⟩,
        ⟨inserted, parent.second, parent.third⟩] : List CoordinateTriangle) at member
      have factors := edge_signed_factors parent.first parent.second parent.third inserted time reading
      cases member with
      | head => exact ⟨time, lower, factors.1⟩
      | tail _ member =>
          cases member with
          | head => exact ⟨1 - time, Arithmetic.sub_nonneg_direct upper, factors.2⟩
          | tail _ impossible => nomatch impossible
  | interior value reading =>
      change face ∈ ([⟨parent.first, parent.second, inserted⟩, ⟨parent.second, parent.third, inserted⟩,
        ⟨parent.third, parent.first, inserted⟩] : List CoordinateTriangle) at member
      have factors := star_signed_factors parent.first parent.second parent.third inserted value reading
      cases member with
      | head => exact ⟨value.thirdWeight, value.thirdPositive.le, factors.1⟩
      | tail _ member =>
          cases member with
          | head => exact ⟨value.firstWeight, value.firstPositive.le, factors.2.1⟩
          | tail _ member =>
              cases member with
              | head => exact ⟨value.secondWeight, value.secondPositive.le, factors.2.2⟩
              | tail _ impossible => nomatch impossible

namespace DiagonalCrossing

/-- Each new diagonal triangle has a bounded factor of the old pair's signed area.

The factor is the actual fraction along the original first diagonal or its
complement. Both common-point equations are used, including endpoint ties.
-/
theorem new_factors {a b c d : Canonical} (crossing : DiagonalCrossing a b c d) :
    coordinateTriangleArea a b d = crossing.firstTime *
      (coordinateTriangleArea a b c + coordinateTriangleArea a c d) ∧
    coordinateTriangleArea b c d = (1 - crossing.firstTime) *
      (coordinateTriangleArea a b c + coordinateTriangleArea a c d) := by
  let p := crossing.crossing
  let t := crossing.firstTime
  let u := crossing.secondTime
  have firstReverse : point p = Affine.affineCombination (1 - (1 - t)) (point c) (1 - t) (point a) :=
    crossing.first_eq.trans (reverse_point (point a) (point c) t)
  have secondReverse : point p = Affine.affineCombination (1 - (1 - u)) (point d) (1 - u) (point b) :=
    crossing.second_eq.trans (reverse_point (point b) (point d) u)
  have oldFirst := edge_signed_factors c a b p (1 - t) firstReverse.symm
  have oldSecond := edge_signed_factors a c d p t crossing.first_eq.symm
  have newFirst := edge_area_sum b d a p u crossing.second_eq.symm
  have newSecond := edge_area_sum d b c p (1 - u) secondReverse.symm
  change coordinateTriangleArea b p a + (coordinateTriangleArea p d a + 0) = _ at newFirst
  change coordinateTriangleArea d p c + (coordinateTriangleArea p b c + 0) = _ at newSecond
  rw [← coordinateTriangleArea_cyclic b p a,
    coordinateTriangleArea_cyclic a p d,
    coordinateTriangleArea_cyclic a b d] at newFirst
  rw [← coordinateTriangleArea_cyclic d p c,
    coordinateTriangleArea_cyclic c p b,
    ← coordinateTriangleArea_cyclic d b c] at newSecond
  rw [oldFirst.2, oldSecond.1,
    ← coordinateTriangleArea_cyclic c a b] at newFirst
  rw [oldSecond.2, oldFirst.1,
    ← coordinateTriangleArea_cyclic c a b] at newSecond
  constructor
  · calc
      _ = (1 - (1 - t)) * coordinateTriangleArea a b c + (t * coordinateTriangleArea a c d + 0) :=
        newFirst.symm
      _ = _ := by ring1
  · calc
      _ = (1 - t) * coordinateTriangleArea a c d + ((1 - t) * coordinateTriangleArea a b c + 0) :=
        newSecond.symm
      _ = _ := by ring1

end DiagonalCrossing

/-- Every leaf of an ordered local insertion sequence has the original orientation factor.

At each replacement the actual child factor is multiplied by the retained
parent factor. In particular, every leaf has a nonnegative multiple of the
original signed area, including collapsed leaves and reversed parents.
-/
theorem Refinement.factor {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (refinement : Refinement original faces) :
    ∀ face ∈ faces, ∃ factor : Rational, 0 ≤ factor ∧
      coordinateTriangleArea face.first face.second face.third =
        factor * coordinateTriangleArea original.first original.second original.third := by
  induction refinement with
  | original =>
      intro face member
      cases member with
      | head => exact ⟨1, by decide, by ring1⟩
      | tail _ impossible => nomatch impossible
  | insert before after parent inserted position previous ih =>
      intro face member
      rcases Membership.mem_append.mp member with beforeMember | remaining
      · exact ih face (Membership.mem_append.mpr (.inl beforeMember))
      · rcases Membership.mem_append.mp remaining with childMember | afterMember
        · obtain ⟨childFactor, childNonnegative, childArea⟩ := children_factor parent inserted position face childMember
          obtain ⟨parentFactor, parentNonnegative, parentArea⟩ :=
            ih parent (Membership.mem_append.mpr (.inr (List.Mem.head after)))
          refine ⟨childFactor * parentFactor,
            Arithmetic.mul_nonneg_direct childNonnegative parentNonnegative, ?_⟩
          calc
            _ = childFactor * coordinateTriangleArea parent.first parent.second parent.third := childArea
            _ = childFactor * (parentFactor * coordinateTriangleArea original.first original.second original.third) :=
              congrArg (fun area : Rational => childFactor * area) parentArea
            _ = _ := by ring1
        · exact ih face (Membership.mem_append.mpr (.inr (List.Mem.tail _ afterMember)))
  | cyclic before after a b c old new first second previous ih =>
      intro face member
      rcases Membership.mem_append.mp member with inBefore | rest
      · exact ih face (Membership.mem_append.mpr (.inl inBefore))
      · rcases Membership.mem_cons.mp rest with equal | inAfter
        · subst face
          obtain ⟨factor, nonnegative, area⟩ := ih old (Membership.mem_append.mpr (.inr (List.Mem.head _)))
          exact ⟨factor, nonnegative, (second.area.trans first.area.symm).trans area⟩
        · exact ih face (Membership.mem_append.mpr (.inr (List.Mem.tail _ inAfter)))
  | flip before between after left right newLeft newRight step previous ih =>
      rcases step with ⟨a, b, c, d, first, second, newFirst, newSecond, crossing⟩
      have leftMember : left ∈ before ++ (left :: (between ++ right :: after)) :=
        Membership.mem_append.mpr (.inr (List.Mem.head _))
      have rightMember : right ∈ before ++ (left :: (between ++ right :: after)) :=
        Membership.mem_append.mpr (.inr (List.Mem.tail _ (Membership.mem_append.mpr (.inr (List.Mem.head _)))))
      obtain ⟨leftFactor, leftNonnegative, leftArea⟩ := ih left leftMember
      obtain ⟨rightFactor, rightNonnegative, rightArea⟩ := ih right rightMember
      have factorNonnegative : 0 ≤ leftFactor + rightFactor :=
        Arithmetic.add_le_add_direct leftNonnegative rightNonnegative
      have oldSum : coordinateTriangleArea a b c + coordinateTriangleArea a c d =
          (leftFactor + rightFactor) * coordinateTriangleArea original.first original.second original.third := by
        calc
          _ = faceArea left + faceArea right := congrArg₂ (· + ·) first.area.symm second.area.symm
          _ = leftFactor * coordinateTriangleArea original.first original.second original.third +
              rightFactor * coordinateTriangleArea original.first original.second original.third :=
            congrArg₂ (· + ·) leftArea rightArea
          _ = _ := by ring1
      have newFactors := crossing.new_factors
      rw [oldSum] at newFactors
      have leftNew : ∃ factor : Rational, 0 ≤ factor ∧
          faceArea newLeft =
            factor * coordinateTriangleArea original.first original.second original.third := by
        refine ⟨crossing.firstTime * (leftFactor + rightFactor),
          Arithmetic.mul_nonneg_direct crossing.firstLower factorNonnegative, ?_⟩
        calc
          _ = coordinateTriangleArea a b d := newFirst.area
          _ = crossing.firstTime * ((leftFactor + rightFactor) *
            coordinateTriangleArea original.first original.second original.third) := newFactors.1
          _ = _ := by ring1
      have rightNew : ∃ factor : Rational, 0 ≤ factor ∧
          faceArea newRight =
            factor * coordinateTriangleArea original.first original.second original.third := by
        refine ⟨(1 - crossing.firstTime) * (leftFactor + rightFactor),
          Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct crossing.firstUpper) factorNonnegative, ?_⟩
        calc
          _ = coordinateTriangleArea b c d := newSecond.area
          _ = (1 - crossing.firstTime) * ((leftFactor + rightFactor) *
            coordinateTriangleArea original.first original.second original.third) := newFactors.2
          _ = _ := by ring1
      intro face member
      rcases Membership.mem_append.mp member with inBefore | rest
      · exact ih face (Membership.mem_append.mpr (.inl inBefore))
      · rcases Membership.mem_cons.mp rest with same | rest
        · subst face
          exact leftNew
        · rcases Membership.mem_append.mp rest with inBetween | rest
          · exact ih face (Membership.mem_append.mpr (.inr (List.Mem.tail _
              (Membership.mem_append.mpr (.inl inBetween)))))
          · rcases Membership.mem_cons.mp rest with same | inAfter
            · subst face
              exact rightNew
            · exact ih face (Membership.mem_append.mpr (.inr (List.Mem.tail _
                (Membership.mem_append.mpr (.inr (List.Mem.tail _ inAfter))))))

namespace DiagonalCrossing

set_option genInjectivity false in
/-- The executable bounded-segment membership decision for the same original coordinates. -/
inductive SegmentDecision (query first last : Canonical) where
  /-- The computed original segment parameter and coordinate reading. -/
  | inside (position : SegmentPosition query first last)
  /-- No bounded parameter on the original segment reads back the query. -/
  | outside (reject : SegmentPosition query first last → False)

constructive_injectivity SegmentDecision

/-- Decide bounded segment membership through the existing degenerate-triangle membership decision.

The triangle repeats the actual final endpoint. Its computed barycentric
weights are combined into the actual segment parameter, retaining endpoints
and coincident segments. A rejection excludes every bounded parameter.
-/
@[expose] def segmentPosition (query first last : Canonical) : SegmentDecision query first last := by
  match LiesOnTriangle.decideMembership (point query) (point first) (point last) (point last) with
  | .inside weights =>
      let t := weights.secondWeight + weights.thirdWeight
      have complement : 1 - t = weights.firstWeight := by
        dsimp only [t]
        calc
          _ = (weights.firstWeight + weights.secondWeight + weights.thirdWeight) -
              (weights.secondWeight + weights.thirdWeight) := by rw [weights.normalized]
          _ = _ := by ring1
      have upper : t ≤ 1 := Arithmetic.le_of_sub_nonneg_direct (by rw [complement]; exact weights.firstNonnegative)
      have split (base coordinate : Rational) :
          base + t * coordinate =
            base + weights.secondWeight * coordinate + weights.thirdWeight * coordinate := by
        dsimp only [t]
        rw [Fraction.Field.mul_comm _ coordinate, Fraction.Field.left_distrib, ← Fraction.Field.add_assoc,
          Fraction.Field.mul_comm coordinate weights.secondWeight,
          Fraction.Field.mul_comm coordinate weights.thirdWeight]
      have reading : Affine.affineCombination (1 - t) (point first) t (point last) = point query := by
        apply Eq.trans _ weights.readback
        apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;>
          rw [complement, split]
      have lower := Arithmetic.add_le_add_direct weights.secondNonnegative weights.thirdNonnegative
      rw [Fraction.Field.zero_add] at lower
      exact .inside ⟨t, lower, upper, reading⟩
  | .outside reject =>
      exact .outside (fun position => reject (by
        rw [← position.reading]
        exact LiesOnTriangle.segment position.time position.lower position.upper
          (vertices_inside (point first) (point last) (point last)).1
          (vertices_inside (point first) (point last) (point last)).2.1))

set_option genInjectivity false in
/-- The first original endpoint found on the other original bounded segment.

If no endpoint is found, all four executable membership rejections are
retained. Their conjunction alone does not prove the segments are disjoint.
-/
inductive EndpointDecision (a b c d : Canonical) where
  /-- The first endpoint of the first segment lies on the second. -/
  | first (position : SegmentPosition a b d)
  /-- The last endpoint of the first segment lies on the second. -/
  | third (position : SegmentPosition c b d)
  /-- The first endpoint of the second segment lies on the first. -/
  | second (position : SegmentPosition b a c)
  /-- The last endpoint of the second segment lies on the first. -/
  | fourth (position : SegmentPosition d a c)
  /-- Each of the four original endpoints is outside the other segment. -/
  | none (first : SegmentPosition a b d → False) (third : SegmentPosition c b d → False)
      (second : SegmentPosition b a c → False) (fourth : SegmentPosition d a c → False)

constructive_injectivity EndpointDecision

/-- Search the four actual endpoints in order and retain every rejection when none is found. -/
@[expose] def endpointDecision (a b c d : Canonical) : EndpointDecision a b c d :=
  match segmentPosition a b d with
  | .inside position => .first position
  | .outside first =>
    match segmentPosition c b d with
    | .inside position => .third position
    | .outside third =>
      match segmentPosition b a c with
      | .inside position => .second position
      | .outside second =>
        match segmentPosition d a c with
        | .inside position => .fourth position
        | .outside fourth => .none first third second fourth

/-- Read an endpoint decision as an actual bounded crossing when an endpoint is found. -/
@[expose] def EndpointDecision.crossing {a b c d : Canonical} :
    EndpointDecision a b c d → Option (DiagonalCrossing a b c d)
  | .first position => some ⟨a, ⟨0, by decide, by decide,
      (by apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1)⟩, position⟩
  | .third position => some ⟨c, ⟨1, by decide, by decide,
      (by apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1)⟩, position⟩
  | .second position => some ⟨b, position, ⟨0, by decide, by decide,
      (by apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1)⟩⟩
  | .fourth position => some ⟨d, position, ⟨1, by decide, by decide,
      (by apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1)⟩⟩
  | .none _ _ _ _ => Option.none

/-- An empty endpoint search excludes the first endpoint from the other segment. -/
theorem EndpointDecision.noFirst {a b c d : Canonical} (search : EndpointDecision a b c d)
    (empty : search.crossing = Option.none) : SegmentPosition a b d → False := by
  cases search with
  | first position => cases empty
  | third position => cases empty
  | second position => cases empty
  | fourth position => cases empty
  | none first third second fourth => exact first

/-- An empty endpoint search excludes the second segment's first endpoint from the first segment. -/
theorem EndpointDecision.noSecond {a b c d : Canonical} (search : EndpointDecision a b c d)
    (empty : search.crossing = Option.none) : SegmentPosition b a c → False := by
  cases search with
  | first position => cases empty
  | third position => cases empty
  | second position => cases empty
  | fourth position => cases empty
  | none first third second fourth => exact second

/-- A collapsed first segment cannot cross if its original point is outside the second segment. -/
theorem firstCollapsed_disjoint {a b c d : Canonical} (same : a = c)
    (outside : SegmentPosition a b d → False) : DiagonalCrossing a b c d → False := by
  intro crossing
  apply outside
  have collapsed (time : Rational) :
      Affine.affineCombination (1 - time) (point a) time (point c) = point a := by
    rw [← same]
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
  have atFirst : point crossing.crossing = point a := crossing.first_eq.trans (collapsed crossing.firstTime)
  exact ⟨crossing.secondTime, crossing.secondLower, crossing.secondUpper,
    crossing.second_eq.symm.trans atFirst⟩

/-- A collapsed second segment cannot cross if its original point is outside the first segment. -/
theorem secondCollapsed_disjoint {a b c d : Canonical} (same : b = d)
    (outside : SegmentPosition b a c → False) : DiagonalCrossing a b c d → False := by
  intro crossing
  apply outside
  have collapsed (time : Rational) :
      Affine.affineCombination (1 - time) (point b) time (point d) = point b := by
    rw [← same]
    apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1
  have atSecond : point crossing.crossing = point b := crossing.second_eq.trans (collapsed crossing.secondTime)
  exact ⟨crossing.firstTime, crossing.firstLower, crossing.firstUpper,
    crossing.first_eq.symm.trans atSecond⟩

set_option genInjectivity false in
/-- The checked result of two proposed original-diagonal parameters.

Each rejected branch proves the first violated candidate condition. A point
mismatch retains both actual computed coordinates and their readings; none of
these branches asserts that some other pair of parameters cannot intersect.
-/
inductive Check (a b c d : Canonical) (firstTime secondTime : Rational) where
  /-- The retained crossing uses both exact proposed parameters. -/
  | accepted (value : DiagonalCrossing a b c d)
      (first_eq : value.firstTime = firstTime) (second_eq : value.secondTime = secondTime)
  /-- The proposed first parameter is below its required lower bound. -/
  | firstBelow (invalid : ¬ 0 ≤ firstTime)
  /-- The proposed first parameter exceeds its required upper bound. -/
  | firstAbove (invalid : ¬ firstTime ≤ 1)
  /-- The proposed second parameter is below its required lower bound. -/
  | secondBelow (invalid : ¬ 0 ≤ secondTime)
  /-- The proposed second parameter exceeds its required upper bound. -/
  | secondAbove (invalid : ¬ secondTime ≤ 1)
  /-- Both bounded candidate points were computed and are distinct. -/
  | distinct (firstPoint secondPoint : Canonical)
      (firstLower : 0 ≤ firstTime) (firstUpper : firstTime ≤ 1)
      (secondLower : 0 ≤ secondTime) (secondUpper : secondTime ≤ 1)
      (firstReading : point firstPoint = Affine.affineCombination (1 - firstTime) (point a) firstTime (point c))
      (secondReading : point secondPoint = Affine.affineCombination (1 - secondTime) (point b) secondTime (point d))
      (different : firstPoint ≠ secondPoint)

constructive_injectivity Check

/-- Check two actual original-diagonal parameters and retain the computed crossing or failed condition.

On the bounded branch both original affine points are computed once. Success
retains the first coordinate as the common crossing; a mismatch retains both
coordinates and proves they differ. Failure concerns the proposed parameters.
-/
@[expose] def check (a b c d : Canonical) (firstTime secondTime : Rational) :
    Check a b c d firstTime secondTime := by
  if firstLower : 0 ≤ firstTime then
    if firstUpper : firstTime ≤ 1 then
      if secondLower : 0 ≤ secondTime then
        if secondUpper : secondTime ≤ 1 then
          let firstPoint := CoordinateFan.coordinate
            (Affine.affineCombination (1 - firstTime) (point a) firstTime (point c))
          let secondPoint := CoordinateFan.coordinate
            (Affine.affineCombination (1 - secondTime) (point b) secondTime (point d))
          if same : firstPoint = secondPoint then
            have secondReading : point firstPoint =
                Affine.affineCombination (1 - secondTime) (point b) secondTime (point d) := by
              rw [same]
              rfl
            exact .accepted ⟨firstPoint, ⟨firstTime, firstLower, firstUpper, rfl⟩,
              ⟨secondTime, secondLower, secondUpper, secondReading.symm⟩⟩ rfl rfl
          else
            exact .distinct firstPoint secondPoint firstLower firstUpper secondLower secondUpper rfl rfl same
        else exact .secondAbove secondUpper
      else exact .secondBelow secondLower
    else exact .firstAbove firstUpper
  else exact .firstBelow firstLower

set_option genInjectivity false in
/-- Cached determinant-quotient candidates for the two original diagonals.

The original directions, offset and determinant bind both numerical
parameters to the same four input coordinates. Division remains total even
when the determinant vanishes; these candidates alone prove no intersection.
-/
structure Parameters (a b c d : Canonical) where
  /-- Direction from the first to third original coordinate. -/
  firstDirection : Point Rational
  /-- Direction from the second to fourth original coordinate. -/
  secondDirection : Point Rational
  /-- Offset from the first to the second original coordinate. -/
  offset : Point Rational
  /-- The three vectors are the actual original displacements. -/
  vectors_eq : firstDirection = displacement (point a) (point c) ∧
    secondDirection = displacement (point b) (point d) ∧ offset = displacement (point a) (point b)
  /-- Shared determinant denominator of both candidates. -/
  denominator : Rational
  /-- The denominator uses the same two retained original directions. -/
  denominator_eq : denominator = positionDeterminant firstDirection secondDirection
  /-- First candidate parameter. -/
  firstTime : Rational
  /-- Second candidate parameter. -/
  secondTime : Rational
  /-- Both candidates use the same retained denominator and displacement vectors. -/
  times_eq : firstTime = positionDeterminant offset secondDirection / denominator ∧
    secondTime = positionDeterminant offset firstDirection / denominator

constructive_injectivity Parameters

/-- Compute the original displacements and shared determinant once, then retain both candidate parameters. -/
@[expose] def parameters (a b c d : Canonical) : Parameters a b c d :=
  let first := displacement (point a) (point c)
  let second := displacement (point b) (point d)
  let offset := displacement (point a) (point b)
  let denominator := positionDeterminant first second
  let firstTime := positionDeterminant offset second / denominator
  let secondTime := positionDeterminant offset first / denominator
  ⟨first, second, offset, ⟨rfl, rfl, rfl⟩, denominator, rfl, firstTime, secondTime, ⟨rfl, rfl⟩⟩

set_option genInjectivity false in
/-- A finite checked attempt using the same retained determinant-quotient candidates.

A candidate rejection identifies only a violated computed candidate
condition. In particular, a zero denominator or rejection does not by itself
prove that the original bounded diagonals are disjoint.
-/
structure Attempt (a b c d : Canonical) where
  /-- The retained original displacements, determinant and candidate parameters. -/
  parameters : Parameters a b c d
  /-- The actual check of those same retained candidate parameters. -/
  result : Check a b c d parameters.firstTime parameters.secondTime
  /-- The retained parameters are the actual determinant-quotient computation. -/
  parameters_eq : parameters = DiagonalCrossing.parameters a b c d
  /-- The retained result is the actual check of those same parameters. -/
  result_eq : result = check a b c d parameters.firstTime parameters.secondTime

constructive_injectivity Attempt

/-- Compute and check the same original-diagonal determinant candidates exactly once. -/
@[expose] def attempt (a b c d : Canonical) : Attempt a b c d :=
  let values := parameters a b c d
  let checked := check a b c d values.firstTime values.secondTime
  ⟨values, checked, rfl, rfl⟩

/-- The original displacement determinants of a bounded crossing satisfy both parameter identities.

The identities use the same retained original directions and offset, and
remain valid when the determinant vanishes or either segment is degenerate.
-/
theorem Parameters.crossing_numerators {a b c d : Canonical} (values : Parameters a b c d)
    (crossing : DiagonalCrossing a b c d) :
    positionDeterminant values.offset values.secondDirection = crossing.firstTime * values.denominator ∧
    positionDeterminant values.offset values.firstDirection = crossing.secondTime * values.denominator := by
  let t := crossing.firstTime
  let u := crossing.secondTime
  have common := crossing.first_eq.symm.trans crossing.second_eq
  have horizontal := congrArg Point.x common
  have vertical := congrArg Point.y common
  change (1 - t) * a.re + t * c.re = (1 - u) * b.re + u * d.re at horizontal
  change (1 - t) * a.im + t * c.im = (1 - u) * b.im + u * d.im at vertical
  have horizontalOffset : b.re - a.re = t * (c.re - a.re) - u * (d.re - b.re) := by
    calc
      _ = (t * (c.re - a.re) - u * (d.re - b.re)) +
          (((1 - u) * b.re + u * d.re) - ((1 - t) * a.re + t * c.re)) := by ring1
      _ = _ := by rw [horizontal]; ring1
  have verticalOffset : b.im - a.im = t * (c.im - a.im) - u * (d.im - b.im) := by
    calc
      _ = (t * (c.im - a.im) - u * (d.im - b.im)) +
          (((1 - u) * b.im + u * d.im) - ((1 - t) * a.im + t * c.im)) := by ring1
      _ = _ := by rw [vertical]; ring1
  constructor
  · rw [values.denominator_eq, values.vectors_eq.1, values.vectors_eq.2.1, values.vectors_eq.2.2]
    dsimp only [displacement, positionDeterminant, point]
    rw [horizontalOffset, verticalOffset]
    ring1
  · rw [values.denominator_eq, values.vectors_eq.1, values.vectors_eq.2.1, values.vectors_eq.2.2]
    dsimp only [displacement, positionDeterminant, point]
    rw [horizontalOffset, verticalOffset]
    ring1

/-- A genuine crossing of nonparallel original diagonals has the retained determinant-quotient parameters.

The two original affine point equations determine both numerator identities.
The nonzero retained denominator then cancels constructively, without choosing
an intersection or claiming anything about the parallel case.
-/
theorem Parameters.of_crossing {a b c d : Canonical} (values : Parameters a b c d)
    (nonzero : values.denominator ≠ 0) (crossing : DiagonalCrossing a b c d) :
    values.firstTime = crossing.firstTime ∧ values.secondTime = crossing.secondTime := by
  have numerators := values.crossing_numerators crossing
  constructor
  · rw [values.times_eq.1]
    exact Fraction.Field.mul_right_cancel_of_ne nonzero
      ((Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).trans numerators.1)
  · rw [values.times_eq.2]
    exact Fraction.Field.mul_right_cancel_of_ne nonzero
      ((Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).trans numerators.2)

/-- The candidate check retained a certified common crossing. -/
@[expose] def Check.Accepted {a b c d : Canonical} {firstTime secondTime : Rational} :
    Check a b c d firstTime secondTime → Prop
  | .accepted _ _ _ => True
  | _ => False

/-- Read the same accepted crossing with its exact proposed parameters. -/
@[expose] def Check.value {a b c d : Canonical} {firstTime secondTime : Rational}
    (result : Check a b c d firstTime secondTime) (accepted : result.Accepted) :
    { value : DiagonalCrossing a b c d // value.firstTime = firstTime ∧ value.secondTime = secondTime } :=
  match result with
  | .accepted value first second => ⟨value, first, second⟩
  | .firstBelow _ => accepted.elim
  | .firstAbove _ => accepted.elim
  | .secondBelow _ => accepted.elim
  | .secondAbove _ => accepted.elim
  | .distinct _ _ _ _ _ _ _ _ _ => accepted.elim

/-- The candidate check accepts the exact bounded parameters of any supplied common crossing. -/
theorem check_accepts {a b c d : Canonical} (crossing : DiagonalCrossing a b c d) :
    (check a b c d crossing.firstTime crossing.secondTime).Accepted := by
  cases check a b c d crossing.firstTime crossing.secondTime with
  | accepted value first second => exact True.intro
  | firstBelow invalid => exact (invalid crossing.firstLower).elim
  | firstAbove invalid => exact (invalid crossing.firstUpper).elim
  | secondBelow invalid => exact (invalid crossing.secondLower).elim
  | secondAbove invalid => exact (invalid crossing.secondUpper).elim
  | distinct firstPoint secondPoint firstLower firstUpper secondLower secondUpper
      firstReading secondReading different =>
      have samePoint : point firstPoint = point secondPoint :=
        firstReading.trans (crossing.first_eq.symm.trans (crossing.second_eq.trans secondReading.symm))
      have same : firstPoint = secondPoint := congrArg CoordinateFan.coordinate samePoint
      exact (different same).elim

/-- A nonparallel determinant attempt accepts whenever the original diagonals have a bounded crossing. -/
theorem Attempt.accepts_of_crossing {a b c d : Canonical} (work : Attempt a b c d)
    (nonzero : work.parameters.denominator ≠ 0) (crossing : DiagonalCrossing a b c d) :
    work.result.Accepted := by
  have times := work.parameters.of_crossing nonzero crossing
  rw [work.result_eq, times.1, times.2]
  exact check_accepts crossing

/-- Recover the attempt's actual crossing from nonparallelity and a bounded-crossing existence proof.

The existence proof only rules out rejection. The returned data are the same
computed and checked crossing retained in the attempt, with both original
candidate parameter identities, and are not selected by choice.
-/
@[expose] def Attempt.crossing {a b c d : Canonical} (work : Attempt a b c d)
    (nonzero : work.parameters.denominator ≠ 0) (existsCrossing : Nonempty (DiagonalCrossing a b c d)) :
    { value : DiagonalCrossing a b c d //
      value.firstTime = work.parameters.firstTime ∧ value.secondTime = work.parameters.secondTime } :=
  have accepted : work.result.Accepted := by
    obtain ⟨crossing⟩ := existsCrossing
    exact work.accepts_of_crossing nonzero crossing
  work.result.value accepted

/-- Decide whether a retained candidate check accepted its computed parameters. -/
@[expose] def Check.acceptedDecision {a b c d : Canonical} {firstTime secondTime : Rational}
    (result : Check a b c d firstTime secondTime) : Decidable result.Accepted := by
  cases result <;> dsimp only [Accepted] <;> infer_instance

set_option genInjectivity false in
/-- A complete bounded-crossing decision tied to one nonparallel computed attempt.

Success retains the exact checked crossing and its two computed parameter
identities. Failure proves that no bounded crossing of the original two
segments exists; the attempt remains available as the decision's index.
-/
inductive NonparallelDecision {a b c d : Canonical} (work : Attempt a b c d) where
  /-- The actual checked candidate is a bounded crossing. -/
  | crossing (value : { value : DiagonalCrossing a b c d //
      value.firstTime = work.parameters.firstTime ∧ value.secondTime = work.parameters.secondTime })
  /-- The original bounded segments have no common crossing. -/
  | disjoint (none : DiagonalCrossing a b c d → False)

constructive_injectivity NonparallelDecision

/-- Decide actual bounded crossing for a nonparallel determinant attempt.

The returned success is read from the existing check. A rejected candidate
excludes every bounded crossing by uniqueness of the nonparallel parameters.
No conclusion is drawn for a zero determinant.
-/
@[expose] def Attempt.decideNonparallel {a b c d : Canonical} (work : Attempt a b c d)
    (nonzero : work.parameters.denominator ≠ 0) : NonparallelDecision work := by
  letI := work.result.acceptedDecision
  if accepted : work.result.Accepted then
    exact .crossing (work.result.value accepted)
  else
    exact .disjoint (fun crossing => accepted (work.accepts_of_crossing nonzero crossing))

set_option genInjectivity false in
/-- A bounded-crossing attempt with an explicit unresolved parallel case.

The accepted result and any unresolved case both retain the same computed
attempt. A failed candidate with zero determinant does not exclude another
crossing, including a coincident or overlapping segment.
-/
inductive Decision {a b c d : Canonical} (work : Attempt a b c d) where
  /-- The actual checked candidate is a bounded crossing. -/
  | crossing (value : { value : DiagonalCrossing a b c d //
      value.firstTime = work.parameters.firstTime ∧ value.secondTime = work.parameters.secondTime })
  /-- The original bounded segments have no common crossing. -/
  | disjoint (none : DiagonalCrossing a b c d → False)
  /-- The rejected candidate has zero direction and offset determinants and requires further classification. -/
  | parallel (zero : work.parameters.denominator = 0)
      (firstZero : positionDeterminant work.parameters.offset work.parameters.secondDirection = 0)
      (secondZero : positionDeterminant work.parameters.offset work.parameters.firstDirection = 0)
      (rejected : ¬ work.result.Accepted)

constructive_injectivity Decision

/-- Dispatch a retained crossing attempt without guessing the parallel case.

A successful candidate is returned even when the determinant vanishes. For a
rejected candidate, nonparallel uniqueness proves disjointness. A nonzero
offset determinant also proves disjointness when the directions are parallel;
otherwise the unresolved branch retains the zero determinants and failed check.
-/
@[expose] def Attempt.decide {a b c d : Canonical} (work : Attempt a b c d) : Decision work := by
  letI := work.result.acceptedDecision
  if accepted : work.result.Accepted then
    exact .crossing (work.result.value accepted)
  else if zero : work.parameters.denominator = 0 then
    if firstZero : positionDeterminant work.parameters.offset work.parameters.secondDirection = 0 then
      if secondZero : positionDeterminant work.parameters.offset work.parameters.firstDirection = 0 then
        exact .parallel zero firstZero secondZero accepted
      else
        exact .disjoint (fun crossing => secondZero (by
          have identity := (work.parameters.crossing_numerators crossing).2
          rw [zero] at identity
          simpa only [mul_zero] using identity))
    else
      exact .disjoint (fun crossing => firstZero (by
        have identity := (work.parameters.crossing_numerators crossing).1
        rw [zero] at identity
        simpa only [mul_zero] using identity))
  else
    exact .disjoint (fun crossing => accepted (work.accepts_of_crossing zero crossing))

set_option genInjectivity false in
/-- The result of combining an original crossing attempt with the ordered endpoint search.

The unresolved branch retains the same zero-determinant candidate, the
actual endpoint search and its empty result. It does not infer disjointness.
-/
inductive Intersection {a b c d : Canonical} (work : Attempt a b c d) where
  /-- The original determinant candidate produced the bounded crossing. -/
  | computed (value : { value : DiagonalCrossing a b c d //
      value.firstTime = work.parameters.firstTime ∧ value.secondTime = work.parameters.secondTime })
  /-- The ordered endpoint search produced an actual bounded crossing. -/
  | endpoint (search : EndpointDecision a b c d) (same : search = endpointDecision a b c d)
      (value : DiagonalCrossing a b c d) (reading : search.crossing = some value)
  /-- The original bounded segments cannot cross. -/
  | disjoint (none : DiagonalCrossing a b c d → False)
  /-- Parallel collinear or degenerate segments need further classification. -/
  | unresolved (zero : work.parameters.denominator = 0)
      (firstZero : positionDeterminant work.parameters.offset work.parameters.secondDirection = 0)
      (secondZero : positionDeterminant work.parameters.offset work.parameters.firstDirection = 0)
      (rejected : ¬ work.result.Accepted) (search : EndpointDecision a b c d)
      (same : search = endpointDecision a b c d) (empty : search.crossing = Option.none)

constructive_injectivity Intersection

/-- Resolve computed and endpoint crossings before retaining a parallel unresolved case. -/
@[expose] def Attempt.intersection {a b c d : Canonical} (work : Attempt a b c d) : Intersection work :=
  match work.decide with
  | .crossing value => .computed value
  | .disjoint reject => .disjoint reject
  | .parallel zero firstZero secondZero rejected =>
    let search := endpointDecision a b c d
    match reading : search.crossing with
    | some value => .endpoint search rfl value reading
    | Option.none =>
      if same : a = c then
        .disjoint (firstCollapsed_disjoint same (search.noFirst reading))
      else if same : b = d then
        .disjoint (secondCollapsed_disjoint same (search.noSecond reading))
      else
        .unresolved zero firstZero secondZero rejected search rfl reading

end DiagonalCrossing

/-- A point on a bounded side supplies the crossing at the endpoint of a diagonal.

The first diagonal ends at the retained side point; the other uses the
same original side and its stored bounded parameter.
-/
def DiagonalCrossing.SegmentPosition.endpointCrossing {query first last : Canonical}
    (position : DiagonalCrossing.SegmentPosition query first last) (opposite : Canonical) :
    DiagonalCrossing opposite first query last := by
  refine ⟨query, ⟨1, by decide, by decide, ?_⟩, position⟩
  apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- A bounded point on a side gives a zero-area ordered side triangle. -/
theorem DiagonalCrossing.SegmentPosition.area_zero {query first last : Canonical}
    (position : DiagonalCrossing.SegmentPosition query first last) :
    coordinateTriangleArea first query last = 0 := by
  have horizontal := congrArg Point.x position.reading
  have vertical := congrArg Point.y position.reading
  change (1 - position.time) * first.re + position.time * last.re = query.re at horizontal
  change (1 - position.time) * first.im + position.time * last.im = query.im at vertical
  dsimp only [coordinateTriangleArea]
  rw [← horizontal, ← vertical]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Remove one bounded boundary vertex from a two-face fan by an actual flip.

The original side point is retained in the second, zero-area occurrence.
The selected face occurrences may use any cyclic presentation, and all
intervening list entries remain in their original order.
-/
def Refinement.boundaryPeel {original : CoordinateTriangle} (before between after : List CoordinateTriangle)
    (apex first middle last : Canonical) (left right : CoordinateTriangle)
    (leftCycle : CyclicFace left apex first middle) (rightCycle : CyclicFace right apex middle last)
    (position : DiagonalCrossing.SegmentPosition middle first last)
    (previous : Refinement original (before ++ (left :: (between ++ right :: after)))) :
    Refinement original (before ++ ((⟨apex, first, last⟩ : CoordinateTriangle) ::
      (between ++ (⟨first, middle, last⟩ : CoordinateTriangle) :: after))) :=
  .flip before between after left right ⟨apex, first, last⟩ ⟨first, middle, last⟩
    ⟨apex, first, middle, last, leftCycle, rightCycle, .inl rfl, .inl rfl, position.endpointCrossing apex⟩ previous

set_option genInjectivity false in
/-- An ordered side chain with each successive middle point bounded by the original first point and its successor.

The first and last coordinates and every intermediate occurrence are retained.
Endpoint ties and repeated coordinates are allowed.
-/
inductive BoundaryChain (first : Canonical) : Canonical → Canonical → List Canonical → Type where
  /-- The current endpoint is the last endpoint. -/
  | done (current : Canonical) : BoundaryChain first current current []
  /-- Keep the actual next occurrence, its bounded position, and the remaining chain. -/
  | step {current last : Canonical} {rest : List Canonical} (next : Canonical)
      (position : DiagonalCrossing.SegmentPosition current first next)
      (tail : BoundaryChain first next last rest) : BoundaryChain first current last (next :: rest)

constructive_injectivity BoundaryChain

set_option genInjectivity false in
/-- The first rejected bounded position in an ordered side-chain attempt.

A later failure retains every preceding computed bounded position and the
same original first point. A rejection concerns this proposed ordered list,
not the existence of another chain or refinement.
-/
inductive BoundaryChain.Failure (first : Canonical) : Canonical → List Canonical → Type where
  /-- The current point is not on the bounded segment from the first point to the next point. -/
  | head {current : Canonical} {rest : List Canonical} (next : Canonical)
      (reject : DiagonalCrossing.SegmentPosition current first next → False) :
      BoundaryChain.Failure first current (next :: rest)
  /-- Retain a successful current position and the first failure in the remaining original list. -/
  | tail {current : Canonical} {rest : List Canonical} (next : Canonical)
      (position : DiagonalCrossing.SegmentPosition current first next)
      (failure : BoundaryChain.Failure first next rest) : BoundaryChain.Failure first current (next :: rest)

constructive_injectivity BoundaryChain.Failure

/-- A rejected position excludes every bounded chain with the same original ordered points. -/
theorem BoundaryChain.Failure.reject {first current : Canonical} {rest : List Canonical}
    (failure : BoundaryChain.Failure first current rest) {last : Canonical}
    (chain : BoundaryChain first current last rest) : False := by
  induction failure generalizing last with
  | head next reject =>
      cases chain with
      | step _ position _ => exact reject position
  | tail next position failure ih =>
      cases chain with
      | step _ _ tail => exact ih tail

set_option genInjectivity false in
/-- Exact result of checking one original ordered list for a bounded side chain. -/
inductive BoundaryChain.Check (first current : Canonical) (rest : List Canonical) where
  /-- All actual successor positions were accepted and retained. -/
  | ready (last : Canonical) (chain : BoundaryChain first current last rest)
  /-- The first failed bounded position is retained with its rejected condition. -/
  | invalid (failure : BoundaryChain.Failure first current rest)

constructive_injectivity BoundaryChain.Check

/-- Check each actual side occurrence once, retaining the computed positions in order.

Success constructs the chain consumed by `BoundaryChain.build` and
`BoundaryChain.refine`. Failure identifies a violated bounded-position
condition and excludes only this proposed ordered coordinate list.
-/
def BoundaryChain.check (first : Canonical) : (current : Canonical) → (rest : List Canonical) →
    BoundaryChain.Check first current rest
  | current, [] => .ready current (.done current)
  | current, next :: rest =>
      match DiagonalCrossing.segmentPosition current first next with
      | .outside reject => .invalid (.head next reject)
      | .inside position =>
          match BoundaryChain.check first next rest with
          | .ready last chain => .ready last (.step next position chain)
          | .invalid failure => .invalid (.tail next position failure)

/-- The ordered fan faces along the successive actual side coordinates. -/
@[expose] def boundaryFanTail (apex current : Canonical) : List Canonical → List CoordinateTriangle
  | [] => []
  | next :: rest => ⟨apex, current, next⟩ :: boundaryFanTail apex next rest

/-- The retained zero-area occurrences produced while removing successive boundary points. -/
@[expose] def boundaryDebris (first current : Canonical) : List Canonical → List CoordinateTriangle
  | [] => []
  | next :: rest => ⟨first, current, next⟩ :: boundaryDebris first next rest

/-- Every removed occurrence of an ordered side chain has zero signed coordinate area. -/
theorem BoundaryChain.debris_zero {first current last : Canonical} {rest : List Canonical}
    (chain : BoundaryChain first current last rest) :
    ∀ face ∈ boundaryDebris first current rest, coordinateTriangleArea face.first face.second face.third = 0 := by
  induction chain with
  | done _ =>
      intro face member
      nomatch member
  | step next position tail ih =>
      intro face member
      change face ∈ (⟨first, _, next⟩ : CoordinateTriangle) :: boundaryDebris first next _ at member
      cases member with
      | head => exact position.area_zero
      | tail _ member => exact ih face member

/-- Construct the ordered side fan from one original face by the retained bounded edge splits.

The recursion first constructs the tail fan and then splits its first face
at the supplied original-coordinate side point. The two children are
cyclically presented from the same original apex, including endpoint ties.
-/
def BoundaryChain.build {first current last : Canonical} {rest : List Canonical}
    (chain : BoundaryChain first current last rest) (apex : Canonical) :
    Refinement ⟨apex, first, last⟩ (⟨apex, first, current⟩ :: boundaryFanTail apex current rest) :=
  match chain with
  | .done _ => .original
  | .step next position tail => by
      have earlier := tail.build apex
      have inserted := Refinement.insert [] (boundaryFanTail apex next _) ⟨apex, first, next⟩ current
        (.secondThird position.time position.lower position.upper position.reading) (by
          simpa only [List.nil_append] using earlier)
      have firstCycle := Refinement.cyclic [] (⟨current, next, apex⟩ :: boundaryFanTail apex next _)
        first current apex ⟨first, current, apex⟩ ⟨apex, first, current⟩
        (.inl rfl) (.inr (.inr rfl)) inserted
      have secondCycle := Refinement.cyclic [⟨apex, first, current⟩] (boundaryFanTail apex next _)
        current next apex ⟨current, next, apex⟩ ⟨apex, current, next⟩
        (.inl rfl) (.inr (.inr rfl)) firstCycle
      simpa only [boundaryFanTail, List.nil_append, List.cons_append, List.append_assoc] using secondCycle
termination_by structural chain

/-- Fold an actual ordered side fan into one face, retaining every removed side occurrence.

Each step uses the bounded position stored for that exact adjacent pair and
performs a `boundaryPeel`. The retained intermediate occurrences, surrounding
prefix and suffix, and original refinement are threaded through the same
finite sequence of flips.
-/
def BoundaryChain.refine {first current last : Canonical} {rest : List Canonical}
    (chain : BoundaryChain first current last rest) {original : CoordinateTriangle}
    (apex : Canonical) (before scraps after : List CoordinateTriangle)
    (previous : Refinement original (before ++ ((⟨apex, first, current⟩ : CoordinateTriangle) ::
      (scraps ++ boundaryFanTail apex current rest ++ after)))) :
    Refinement original (before ++ ((⟨apex, first, last⟩ : CoordinateTriangle) ::
      (scraps ++ boundaryDebris first current rest ++ after))) :=
  match chain with
  | .done _ => by
      simpa only [boundaryFanTail, boundaryDebris, List.nil_append, List.append_assoc] using previous
  | .step next position tail => by
      have peeled := Refinement.boundaryPeel before scraps (boundaryFanTail apex next _ ++ after)
        apex first current next ⟨apex, first, current⟩ ⟨apex, current, next⟩
        (.inl rfl) (.inl rfl) position (by
          simpa only [boundaryFanTail, List.append_assoc, List.cons_append] using previous)
      have continued := tail.refine apex before (scraps ++ [⟨first, current, next⟩]) after (by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using peeled)
      simpa only [boundaryDebris, List.append_assoc, List.cons_append, List.nil_append] using continued
termination_by structural chain

/-- Replace a three-face boundary fan by two diagonal faces and its retained side triangle.

The first flip uses the supplied bounded crossing of the original diagonals.
The second uses the same retained side point as a bounded endpoint crossing.
All intervening face occurrences remain in order, including the final
zero-area side triangle and any coincident endpoints.
-/
def Refinement.boundaryFan {original : CoordinateTriangle} (before betweenFirst betweenLast after :
    List CoordinateTriangle) (a b c d middle : Canonical)
    (crossing : DiagonalCrossing a b middle d)
    (position : DiagonalCrossing.SegmentPosition middle c d)
    (previous : Refinement original (before ++
      ((⟨middle, b, c⟩ : CoordinateTriangle) :: (betweenFirst ++
        (⟨middle, a, b⟩ : CoordinateTriangle) :: (betweenLast ++
          (⟨a, middle, d⟩ : CoordinateTriangle) :: after))))) :
    Refinement original (before ++
      ((⟨b, c, d⟩ : CoordinateTriangle) :: (betweenFirst ++
        (⟨a, b, d⟩ : CoordinateTriangle) :: (betweenLast ++
          (⟨c, middle, d⟩ : CoordinateTriangle) :: after)))) := by
  have first : Refinement original ((before ++ ((⟨middle, b, c⟩ : CoordinateTriangle) :: betweenFirst)) ++
      ((⟨a, b, d⟩ : CoordinateTriangle) :: (betweenLast ++ (⟨b, middle, d⟩ : CoordinateTriangle) :: after))) :=
    .flip (before ++ ((⟨middle, b, c⟩ : CoordinateTriangle) :: betweenFirst)) betweenLast after
      ⟨middle, a, b⟩ ⟨a, middle, d⟩ ⟨a, b, d⟩ ⟨b, middle, d⟩
      ⟨a, b, middle, d, .inr (.inr rfl), .inl rfl, .inl rfl, .inl rfl, crossing⟩ (by
        simpa only [List.append_assoc, List.cons_append] using previous)
  have second := Refinement.boundaryPeel before (betweenFirst ++ ((⟨a, b, d⟩ : CoordinateTriangle) :: betweenLast))
    after b c middle d ⟨middle, b, c⟩ ⟨b, middle, d⟩ (.inr (.inr rfl)) (.inl rfl) position (by
      simpa only [List.append_assoc, List.cons_append] using first)
  simpa only [List.append_assoc, List.cons_append] using second

/-- The Gaussian affine side computation reads as the same rational plane interpolation. -/
theorem affineLine_point (first last : Canonical) (time : Rational) :
    point (Rational.Affine.line first (last - first) time) =
      Affine.affineCombination (1 - time) (point first) time (point last) := by
  apply Point.ext <;>
    simp only [point, Rational.Affine.line, Affine.affineCombination,
      Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im, Basic.sub_re, Basic.sub_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- Replay one actual cached affine crossing as bounded splits of its displayed face occurrence.

The cyclic apex, both original computed fractions, both cached crossing
coordinates and all three cached child occurrences are used directly. The
result records their actual ordered two-split and cyclic-presentation steps,
including endpoint coincidences and degenerate children.
-/
def Refinement.replayCut {original triangle : CoordinateTriangle} {first last : Canonical}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex)
    (before after : List CoordinateTriangle) (previous : Refinement original (before ++ triangle :: after)) :
    Refinement original (before ++ cached.children.2.2 :: cached.children.1 :: cached.children.2.1 :: after) := by
  have oldCycle : CyclicFace triangle triangle.first triangle.second triangle.third := by
    left
    cases triangle
    rfl
  have newCycle : CyclicFace cached.original triangle.first triangle.second triangle.third := by
    rw [cached.original_eq]
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) apex.1
    · left
      simpa only using AffineCut.rotate_zero triangle
    · exact .inr (.inl (AffineCut.rotate_one triangle))
    · exact .inr (.inr (AffineCut.rotate_two triangle))
  have rotated : Refinement original (before ++ cached.original :: after) :=
    .cyclic before after triangle.first triangle.second triangle.third triangle cached.original oldCycle newCycle
      previous
  have firstReading : Affine.affineCombination (1 - cached.fractions.1) (point cached.original.first)
      cached.fractions.1 (point cached.original.second) = point cached.points.1 := by
    have same := congrArg Prod.fst cached.points_eq
    rw [same]
    exact (affineLine_point cached.original.first cached.original.second cached.fractions.1).symm
  have lastReading : Affine.affineCombination (1 - cached.fractions.2) (point cached.original.first)
      cached.fractions.2 (point cached.original.third) = point cached.points.2 := by
    have same := congrArg Prod.snd cached.points_eq
    rw [same]
    exact (affineLine_point cached.original.first cached.original.third cached.fractions.2).symm
  have cut := Refinement.cutAtFirst before after cached.original.first cached.original.second cached.original.third
    cached.points.1 cached.points.2 cached.fractions.1 cached.fractions.2 cached.bounds.1.1.le cached.bounds.1.2
    cached.bounds.2.1.le cached.bounds.2.2 firstReading lastReading (by
      cases h : cached.original
      simpa only [h] using rotated)
  rw [cached.children_eq, AffineCut.childFactory_third, AffineCut.childFactory_first,
    AffineCut.childFactory_second]
  exact cut

/-- Refine one original face using its retained total affine-line cut.

The on-line and one-sided alternatives retain the original occurrence.
The crossing alternative replays the same stored crossing cache and keeps
its three actual children in the order produced by the local splits.
-/
@[expose] def cutFace {first last : Canonical} {triangle : CoordinateTriangle}
    (cut : AffineCut.Cut first last triangle) : Σ leaves, Refinement triangle leaves := by
  rcases cut with ⟨original, rfl, branch, _, work⟩
  cases branch with
  | inl onLine => exact ⟨[original], .original⟩
  | inr remaining =>
    cases remaining with
    | inl oneSide => exact ⟨[original], .original⟩
    | inr apex =>
      let cached := work.val
      refine ⟨[cached.children.2.2, cached.children.1, cached.children.2.1], ?_⟩
      simpa only [List.nil_append] using Refinement.replayCut cached [] [] .original

/-- Read the crossing cache retained by an actual cut with a crossing classification.

The classification equality selects the dependent work already stored in
the cut. Neither the classifier nor the crossing factory is rerun.
-/
@[expose] def cutCrossingCache {first last : Canonical} {triangle : CoordinateTriangle}
    (cut : AffineCut.Cut first last triangle) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    AffineCut.CrossingCache first last cut.original apex :=
  (Eq.mp (congrArg (AffineCut.Classification.Work first last cut.original) branch) cut.work).val

/-- The retained crossing cache is the factory result for the same original cut and apex. -/
theorem cutCrossingCache_factory {first last : Canonical} {triangle : CoordinateTriangle}
    (cut : AffineCut.Cut first last triangle) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    cutCrossingCache cut apex branch = AffineCut.acquireCrossing first last cut.original apex :=
  (Eq.mp (congrArg (AffineCut.Classification.Work first last cut.original) branch) cut.work).property

/-- The local refinement leaves are exactly the stored crossing cache's ordered children.

The original cut, its selected classification and its dependent branch work
are the same values consumed by `cutFace`.
-/
theorem cutFace_crossing_leaves {first last : Canonical} {triangle : CoordinateTriangle}
    (cut : AffineCut.Cut first last triangle) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    let cached := cutCrossingCache cut apex branch
    (cutFace cut).1 = [cached.children.2.2, cached.children.1, cached.children.2.1] := by
  rcases cut with ⟨original, rfl, classification, classificationEq, branchWork⟩
  cases classification with
  | inl onLine => cases branch
  | inr remaining =>
      cases remaining with
      | inl oneSide => cases branch
      | inr selected =>
          cases branch
          rfl

/-- An actual on-line cut retains the one original face occurrence. -/
theorem cutFace_onLine_leaves {first last : Canonical} {triangle : CoordinateTriangle}
    (cut : AffineCut.Cut first last triangle)
    (onLine : {_value : Unit // AffineCut.OnLine first last cut.original})
    (branch : cut.classification = .inl onLine) : (cutFace cut).1 = [triangle] := by
  rcases cut with ⟨original, rfl, classification, classificationEq, branchWork⟩
  cases classification with
  | inl selected =>
      cases branch
      rfl
  | inr remaining => cases branch

/-- An actual one-sided cut retains the one original face occurrence. -/
theorem cutFace_oneSide_leaves {first last : Canonical} {triangle : CoordinateTriangle}
    (cut : AffineCut.Cut first last triangle)
    (side : {positive : Bool // AffineCut.InHalf positive first last cut.original ∧
      ¬ AffineCut.OnLine first last cut.original})
    (branch : cut.classification = .inr (.inl side)) : (cutFace cut).1 = [triangle] := by
  rcases cut with ⟨original, rfl, classification, classificationEq, branchWork⟩
  cases classification with
  | inl onLine => cases branch
  | inr remaining =>
      cases remaining with
      | inl selected =>
          cases branch
          rfl
      | inr apex => cases branch

/-- Each retained local cut leaf lies on the cutting line or in one of its closed half-planes.

The alternatives use the actual stored classification and, for a crossing,
the half-plane certificates of the same cached child occurrences.
-/
theorem cutFace_half {first last : Canonical} {triangle : CoordinateTriangle}
    (cut : AffineCut.Cut first last triangle) :
    ∀ face ∈ (cutFace cut).1, AffineCut.OnLine first last face ∨
      ∃ side : Bool, AffineCut.InHalf side first last face := by
  rcases cut with ⟨original, rfl, branch, branchEq, work⟩
  cases branch with
  | inl onLine =>
      intro face member
      change face ∈ [original] at member
      cases member with
      | head => exact .inl onLine.property
      | tail _ impossible => nomatch impossible
  | inr remaining =>
    cases remaining with
    | inl half =>
        intro face member
        change face ∈ [original] at member
        cases member with
        | head => exact .inr ⟨half.val, half.property.1⟩
        | tail _ impossible => nomatch impossible
    | inr apex =>
        let cached := work.val
        have halves := cached.children_halves
        intro face member
        change face ∈ [cached.children.2.2, cached.children.1, cached.children.2.1] at member
        cases member with
        | head => exact .inr ⟨!apex.2.val, halves.2.2⟩
        | tail _ member =>
          cases member with
          | head => exact .inr ⟨apex.2.val, halves.1⟩
          | tail _ member =>
            cases member with
            | head => exact .inr ⟨!apex.2.val, halves.2.1⟩
            | tail _ impossible => nomatch impossible

set_option genInjectivity false in
/-- The actual line cuts and their local refinements for an ordered list of face occurrences.

Every entry retains the original face, its full classification and branch
cache, and the once-computed local refinement together with its factory
identity. Repeated faces remain separate occurrences in the list.
-/
inductive LineCuts (first last : Canonical) : List CoordinateTriangle → Type where
  /-- An empty face list has no cut work. -/
  | nil : LineCuts first last []
  /-- Retain the original cut and its local refinement before the remaining occurrences. -/
  | cons {face : CoordinateTriangle} {rest : List CoordinateTriangle}
      (cut : AffineCut.Cut first last face)
      (localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut})
      (tail : LineCuts first last rest) : LineCuts first last (face :: rest)

constructive_injectivity LineCuts

/-- Compute and retain one actual affine cut and local refinement for each ordered face. -/
@[expose] def LineCuts.build (first last : Canonical) : (faces : List CoordinateTriangle) → LineCuts first last faces
  | [] => .nil
  | face :: rest =>
      let cut := AffineCut.build first last face
      let localWork := cutFace cut
      .cons cut ⟨localWork, rfl⟩ (LineCuts.build first last rest)

/-- The empty input produces no retained cuts. -/
theorem LineCuts.build_nil (first last : Canonical) :
    LineCuts.build first last [] = .nil := (rfl)

/-- The first retained cut and local work come from the original face. -/
theorem LineCuts.build_cons (first last : Canonical) (face : CoordinateTriangle)
    (rest : List CoordinateTriangle) :
    LineCuts.build first last (face :: rest) =
      .cons (AffineCut.build first last face) ⟨cutFace (AffineCut.build first last face), rfl⟩
        (LineCuts.build first last rest) := (rfl)

/-- Read the ordered concatenation of the same cached local leaves. -/
@[expose] def LineCuts.leaves {first last : Canonical} {faces : List CoordinateTriangle} :
    LineCuts first last faces → List CoordinateTriangle
  | .nil => []
  | .cons _ localWork tail => localWork.val.1 ++ tail.leaves

/-- An empty cut bank has no retained leaves. -/
theorem LineCuts.leaves_nil (first last : Canonical) :
    (LineCuts.nil : LineCuts first last []).leaves = [] := (rfl)

/-- The leaves of a cut bank start with the original cached local leaves. -/
theorem LineCuts.leaves_cons {first last : Canonical} {face : CoordinateTriangle}
    {rest : List CoordinateTriangle} (cut : AffineCut.Cut first last face)
    (localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut})
    (tail : LineCuts first last rest) :
    (LineCuts.cons cut localWork tail).leaves = localWork.val.1 ++ tail.leaves := (rfl)

/-- Every cached leaf is on the actual cutting line or in one of its closed half-planes. -/
theorem LineCuts.halves {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) :
    ∀ face ∈ work.leaves, AffineCut.OnLine first last face ∨
      ∃ side : Bool, AffineCut.InHalf side first last face := by
  induction work with
  | nil =>
      intro face member
      nomatch member
  | @cons parent rest cut localWork tail ih =>
      intro face member
      change face ∈ localWork.val.1 ++ tail.leaves at member
      rcases Membership.mem_append.mp member with localMember | tailMember
      · have same := congrArg (fun value : Σ leaves, Refinement parent leaves => value.1) localWork.property
        exact cutFace_half cut face (Eq.mp (congrArg (fun leaves => face ∈ leaves) same) localMember)
      · exact ih face tailMember

/-- Every literal vertex of an input occurrence remains in the retained line-cut leaves. -/
theorem LineCuts.vertices {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (vertex : Canonical) (initial : HasVertex faces vertex) :
    HasVertex work.leaves vertex := by
  induction work with
  | nil =>
      obtain ⟨face, member, _⟩ := initial
      nomatch member
  | @cons parent rest cut localWork tail ih =>
      obtain ⟨face, member, atFace⟩ := initial
      cases member with
      | head =>
          obtain ⟨child, childMember, atChild⟩ := localWork.val.2.vertices vertex atFace
          exact ⟨child, Membership.mem_append.mpr (.inl childMember), atChild⟩
      | tail _ member =>
          obtain ⟨child, childMember, atChild⟩ := ih ⟨face, member, atFace⟩
          exact ⟨child, Membership.mem_append.mpr (.inr childMember), atChild⟩

/-- Cutting an ordered face list preserves any triangle-closed property of all its original vertices. -/
theorem LineCuts.preserves {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (predicate : Point Rational → Prop)
    (closed : TriangleClosed predicate)
    (initial : ∀ face ∈ faces, predicate (point face.first) ∧ predicate (point face.second) ∧
      predicate (point face.third)) :
    ∀ face ∈ work.leaves, predicate (point face.first) ∧ predicate (point face.second) ∧
      predicate (point face.third) := by
  induction work with
  | nil =>
      intro face member
      nomatch member
  | @cons parent rest cut localWork tail ih =>
      intro face member
      change face ∈ localWork.val.1 ++ tail.leaves at member
      rcases Membership.mem_append.mp member with localMember | tailMember
      · exact localWork.val.2.preserves predicate closed (initial parent (List.Mem.head _)) face localMember
      · apply ih
        · intro other otherMember
          exact initial other (List.Mem.tail _ otherMember)
        · exact tailMember

/-- Each later cut preserves the independently selected closed half-plane of each input face. -/
theorem LineCuts.inherits_half {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (lineFirst lineLast : Canonical)
    (initial : ∀ face ∈ faces, ∃ side : Bool, AffineCut.InHalf side lineFirst lineLast face) :
    ∀ face ∈ work.leaves, ∃ side : Bool, AffineCut.InHalf side lineFirst lineLast face := by
  induction work with
  | nil =>
      intro face member
      nomatch member
  | @cons parent rest cut localWork tail ih =>
      intro face member
      change face ∈ localWork.val.1 ++ tail.leaves at member
      rcases Membership.mem_append.mp member with localMember | tailMember
      · obtain ⟨side, bounds⟩ := initial parent (List.Mem.head _)
        have kept := localWork.val.2.preserves
          (fun p => 0 ≤ AffineCut.reading side lineFirst lineLast (CoordinateFan.coordinate p))
          (half_triangleClosed side lineFirst lineLast) bounds face localMember
        exact ⟨side, kept⟩
      · exact ih (fun other otherMember => initial other (List.Mem.tail _ otherMember)) face tailMember

/-- Splice the retained local cut steps into one existing ordered refinement.

The surrounding occurrences keep their order. Each local refinement is
read from the stored entry, so neither its cut nor its leaves are recomputed.
-/
def LineCuts.refine {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) {original : CoordinateTriangle}
    (before after : List CoordinateTriangle)
    (previous : Refinement original (before ++ faces ++ after)) :
    Refinement original (before ++ work.leaves ++ after) :=
  match work with
  | .nil => by simpa only [LineCuts.leaves, List.nil_append] using previous
  | @LineCuts.cons _ _ face rest cut localWork tail => by
      have selected : Refinement original (before ++ face :: (rest ++ after)) := by
        simpa only [List.append_assoc, List.cons_append] using previous
      have inserted := localWork.val.2.splice before (rest ++ after) selected
      have retained : Refinement original ((before ++ localWork.val.1) ++ rest ++ after) := by
        simpa only [List.append_assoc] using inserted
      have following := LineCuts.refine tail (before ++ localWork.val.1) after retained
      simpa only [LineCuts.leaves, List.append_assoc] using following
termination_by structural work

set_option genInjectivity false in
/-- Successive affine-line cuts of the same ordered face occurrences.

Each stage retains its complete per-occurrence cuts. The next stage is
indexed by the exact cached leaves of the preceding stage.
-/
inductive LineSequence : List (Canonical × Canonical) → List CoordinateTriangle → Type where
  /-- No further line leaves the current occurrences unchanged. -/
  | nil {faces : List CoordinateTriangle} : LineSequence [] faces
  /-- Cut every current occurrence, then continue from those same cached leaves. -/
  | cons {first last : Canonical} {lines : List (Canonical × Canonical)}
      {faces : List CoordinateTriangle} (work : LineCuts first last faces)
      (tail : LineSequence lines work.leaves) : LineSequence ((first, last) :: lines) faces

constructive_injectivity LineSequence

/-- Compute each successive cut once, passing its stored leaves to the next line. -/
@[expose] def LineSequence.build : (lines : List (Canonical × Canonical)) →
    (faces : List CoordinateTriangle) → LineSequence lines faces
  | [], _ => .nil
  | (first, last) :: lines, faces =>
      let work := LineCuts.build first last faces
      .cons work (LineSequence.build lines work.leaves)

/-- Building no further lines returns the original empty sequence. -/
theorem LineSequence.build_nil (faces : List CoordinateTriangle) :
    LineSequence.build [] faces = .nil := (rfl)

/-- The first constructed stage retains its actual cuts and their cached leaves. -/
theorem LineSequence.build_cons (first last : Canonical) (lines : List (Canonical × Canonical))
    (faces : List CoordinateTriangle) :
    LineSequence.build ((first, last) :: lines) faces =
      .cons (LineCuts.build first last faces)
        (LineSequence.build lines (LineCuts.build first last faces).leaves) := (rfl)

/-- Read the final ordered occurrences from the retained sequence. -/
@[expose] def LineSequence.leaves {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle} :
    LineSequence lines faces → List CoordinateTriangle
  | .nil => faces
  | .cons _ tail => tail.leaves

/-- A sequence with no cuts reads the unchanged original face occurrences. -/
theorem LineSequence.leaves_nil (faces : List CoordinateTriangle) :
    (LineSequence.nil : LineSequence [] faces).leaves = faces := (rfl)

/-- A sequence reads its final leaves from the retained tail. -/
theorem LineSequence.leaves_cons {first last : Canonical} {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} (work : LineCuts first last faces)
    (tail : LineSequence lines work.leaves) :
    (LineSequence.cons work tail).leaves = tail.leaves := (rfl)

/-- Prepend a short face list directly without `List.appendTR` reversals. -/
private def prependFaces : List CoordinateTriangle → List CoordinateTriangle → List CoordinateTriangle
  | [], rest => rest
  | head :: tail, rest => head :: prependFaces tail rest

/-- Direct face prepending agrees with standard list append. -/
private theorem prependFaces_eq : (left right : List CoordinateTriangle) →
    prependFaces left right = left ++ right
  | [], _ => rfl
  | head :: tail, right => congrArg (head :: ·) (prependFaces_eq tail right)

/-- Collect the cached local leaves of one line-cut stage without `List.appendTR` reversals. -/
def LineCuts.leavesFast {first last : Canonical} {faces : List CoordinateTriangle} :
    LineCuts first last faces → List CoordinateTriangle
  | .nil => []
  | .cons _ localWork tail => prependFaces localWork.val.1 tail.leavesFast

/-- Fast single-stage leaf collection agrees identically with `LineCuts.leaves`. -/
theorem LineCuts.leavesFast_eq {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : work.leavesFast = work.leaves := by
  induction work with
  | nil => rfl
  | cons _ localWork tail ih =>
      change prependFaces localWork.val.1 tail.leavesFast = localWork.val.1 ++ tail.leaves
      rw [prependFaces_eq, ih]

/-- Read the final leaves of a line sequence in one pass without materializing intermediate stages. -/
def LineSequence.leavesFast {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle} :
    LineSequence lines faces → List CoordinateTriangle
  | .nil => faces
  | .cons work .nil => work.leavesFast
  | .cons _ (.cons nextWork nextTail) => LineSequence.leavesFast (.cons nextWork nextTail)

/-- Fast final-leaf readback agrees identically with `LineSequence.leaves`. -/
theorem LineSequence.leavesFast_eq {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (seq : LineSequence lines faces) : seq.leavesFast = seq.leaves := by
  induction seq with
  | nil => rfl
  | cons work tail ih =>
      cases tail with
      | nil => exact work.leavesFast_eq
      | cons nextWork nextTail => exact ih

/-- Successive actual cuts preserve a triangle-closed property of every original face vertex. -/
theorem LineSequence.preserves {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) (predicate : Point Rational → Prop)
    (closed : TriangleClosed predicate)
    (initial : ∀ face ∈ faces, predicate (point face.first) ∧ predicate (point face.second) ∧
      predicate (point face.third)) :
    ∀ face ∈ work.leaves, predicate (point face.first) ∧ predicate (point face.second) ∧
      predicate (point face.third) := by
  induction work with
  | nil => exact initial
  | cons first tail ih => exact ih (first.preserves predicate closed initial)

/-- Successive actual line cuts retain every literal input vertex in their final occurrences. -/
theorem LineSequence.vertices {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) (vertex : Canonical) (initial : HasVertex faces vertex) :
    HasVertex work.leaves vertex := by
  induction work with
  | nil => exact initial
  | cons first tail ih => exact ih (first.vertices vertex initial)

/-- Every original box corner remains a final vertex after the supplied actual line cuts. -/
theorem CornerInsertions.corners_after_lines {parent : CoordinateTriangle} {box : Box}
    (work : CornerInsertions parent box) {lines : List (Canonical × Canonical)}
    (cuts : LineSequence lines work.leaves) :
    ∀ index : Fin 4, HasVertex cuts.leaves (Corners.sideStart box index) := by
  intro index
  exact cuts.vertices (Corners.sideStart box index) (work.corners index)

/-- Every later cut retains any original closed box containing all current face vertices. -/
theorem LineSequence.preserves_box {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) (box : Box)
    (initial : ∀ face ∈ faces, box.Contains face.first ∧ box.Contains face.second ∧ box.Contains face.third) :
    ∀ face ∈ work.leaves, box.Contains face.first ∧ box.Contains face.second ∧ box.Contains face.third := by
  have adopted : ∀ face ∈ faces, box.Contains (CoordinateFan.coordinate (point face.first)) ∧
      box.Contains (CoordinateFan.coordinate (point face.second)) ∧
      box.Contains (CoordinateFan.coordinate (point face.third)) := by
    intro face member
    exact initial face member
  have retained := work.preserves (fun p => box.Contains (CoordinateFan.coordinate p))
    (box_triangleClosed box) adopted
  intro face member
  exact retained face member

/-- Every later stage preserves the independently selected half-plane of each input occurrence. -/
theorem LineSequence.inherits_half {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) (first last : Canonical)
    (initial : ∀ face ∈ faces, ∃ side : Bool, AffineCut.InHalf side first last face) :
    ∀ face ∈ work.leaves, ∃ side : Bool, AffineCut.InHalf side first last face := by
  induction work with
  | nil => exact initial
  | cons cut tail ih => exact ih (cut.inherits_half first last initial)

/-- Every final occurrence lies in a closed half-plane of every actual line in the sequence.

The selected side may vary between occurrences and lines. Line ties are
included in either closed half-plane, and subsequent cuts preserve the
selected side of their own actual parent occurrence.
-/
theorem LineSequence.all_halves {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) : ∀ line ∈ lines, ∀ face ∈ work.leaves,
      ∃ side : Bool, AffineCut.InHalf side line.1 line.2 face := by
  induction work with
  | nil =>
      intro line member
      nomatch member
  | @cons first last lines faces cut tail ih =>
      intro line member
      cases member with
      | head =>
          apply tail.inherits_half first last
          intro face faceMember
          rcases cut.halves face faceMember with onLine | ⟨side, bounds⟩
          · refine ⟨true, ?_⟩
            change 0 ≤ AffineCut.reading true first last face.first ∧
              0 ≤ AffineCut.reading true first last face.second ∧
                0 ≤ AffineCut.reading true first last face.third
            rw [AffineCut.level_zero onLine.1, AffineCut.level_zero onLine.2.1,
              AffineCut.level_zero onLine.2.2]
            exact ⟨le_refl _, le_refl _, le_refl _⟩
          · exact ⟨side, bounds⟩
      | tail _ member => exact ih line member

/-- Every final leaf is on, or lies in one closed half-plane of, the actual last cutting line. -/
theorem LineSequence.last_halves (lines : List (Canonical × Canonical))
    {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineSequence (lines ++ [(first, last)]) faces) :
    ∀ face ∈ work.leaves, AffineCut.OnLine first last face ∨
      ∃ side : Bool, AffineCut.InHalf side first last face := by
  induction lines generalizing faces with
  | nil =>
      cases work with
      | cons cut tail =>
          cases tail with
          | nil => exact cut.halves
  | cons line rest ih =>
      cases work with
      | cons cut tail => exact ih tail

/-- Replay all retained line cuts as local refinement steps in their original order. -/
def LineSequence.refine {lines : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    (work : LineSequence lines faces) {original : CoordinateTriangle}
    (before after : List CoordinateTriangle)
    (previous : Refinement original (before ++ faces ++ after)) :
    Refinement original (before ++ work.leaves ++ after) :=
  match work with
  | .nil => previous
  | .cons first tail => tail.refine before after (first.refine before after previous)
termination_by structural work

/-- The four actual oriented side lines of the original rational box, in boundary order. -/
@[expose] def boxLines (box : Box) : List (Canonical × Canonical) :=
  [(Corners.sideStart box 0, Corners.sideFinish box 0),
   (Corners.sideStart box 1, Corners.sideFinish box 1),
   (Corners.sideStart box 2, Corners.sideFinish box 2),
   (Corners.sideStart box 3, Corners.sideFinish box 3)]

/-- The original box lines follow the four oriented sides in boundary order. -/
theorem boxLines_eq (box : Box) :
    boxLines box =
      [(Corners.sideStart box 0, Corners.sideFinish box 0),
       (Corners.sideStart box 1, Corners.sideFinish box 1),
       (Corners.sideStart box 2, Corners.sideFinish box 2),
       (Corners.sideStart box 3, Corners.sideFinish box 3)] := (rfl)

/-- Compute all four original side-line cuts of the original coordinate triangle.

The resulting ordered stages retain each actual cut and the preceding
stage's leaves. Further local work is needed to select the box diagonal
triangles and identify exterior occurrences.
-/
@[expose] def boxLineSequence (box : Box) (triangle : CoordinateTriangle) :
    LineSequence (boxLines box) [triangle] :=
  LineSequence.build (boxLines box) [triangle]

/-- The box sequence is built from its original ordered side lines and triangle. -/
theorem boxLineSequence_eq (box : Box) (triangle : CoordinateTriangle) :
    boxLineSequence box triangle = LineSequence.build (boxLines box) [triangle] := (rfl)

/-- The inward coordinate distance from one original oriented box side. -/
@[expose] def sideDistance (box : Box) (side : Fin 4) (value : Canonical) : Rational :=
  if side.val = 0 then value.im - box.yLower
  else if side.val = 1 then box.xUpper - value.re
  else if side.val = 2 then box.yUpper - value.im
  else value.re - box.xLower

/-- The bottom-side inward distance is the height above the lower edge. -/
theorem sideDistance_bottom (box : Box) (value : Canonical) :
    sideDistance box 0 value = value.im - box.yLower := (rfl)

/-- The right-side inward distance is the distance left of the upper x-coordinate. -/
theorem sideDistance_right (box : Box) (value : Canonical) :
    sideDistance box 1 value = box.xUpper - value.re := (rfl)

/-- The top-side inward distance is the distance below the upper y-coordinate. -/
theorem sideDistance_top (box : Box) (value : Canonical) :
    sideDistance box 2 value = box.yUpper - value.im := (rfl)

/-- The left-side inward distance is the distance right of the lower x-coordinate. -/
theorem sideDistance_left (box : Box) (value : Canonical) :
    sideDistance box 3 value = value.re - box.xLower := (rfl)

/-- The positive length of one original side of a proper box. -/
def sideLength (box : Box) (side : Fin 4) : Rational :=
  if side.val = 0 ∨ side.val = 2 then box.xUpper - box.xLower
  else box.yUpper - box.yLower

/-- Every side of a proper box has strictly positive original length. -/
theorem sideLength_pos (box : Box) (proper : box.Proper) (side : Fin 4) :
    0 < sideLength box side := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · exact Arithmetic.sub_pos_direct proper.1
  · exact Arithmetic.sub_pos_direct proper.2
  · exact Arithmetic.sub_pos_direct proper.1
  · exact Arithmetic.sub_pos_direct proper.2

/-- The original counterclockwise side reading is its length times inward distance. -/
theorem side_reading (box : Box) (side : Fin 4) (value : Canonical) :
    AffineCut.reading true (Corners.sideStart box side) (Corners.sideFinish box side) value =
      sideLength box side * sideDistance box side value := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
  · change (box.xUpper - box.xLower) * (value.im - box.yLower) -
      (box.yLower - box.yLower) * (value.re - box.xLower) =
      (box.xUpper - box.xLower) * (value.im - box.yLower)
    ring1
  · change (box.xUpper - box.xUpper) * (value.im - box.yLower) -
      (box.yUpper - box.yLower) * (value.re - box.xUpper) =
      (box.yUpper - box.yLower) * (box.xUpper - value.re)
    ring1
  · change (box.xLower - box.xUpper) * (value.im - box.yUpper) -
      (box.yUpper - box.yUpper) * (value.re - box.xUpper) =
      (box.xUpper - box.xLower) * (box.yUpper - value.im)
    ring1
  · change (box.xLower - box.xLower) * (value.im - box.yUpper) -
      (box.yLower - box.yUpper) * (value.re - box.xLower) =
      (box.yUpper - box.yLower) * (value.re - box.xLower)
    ring1

/-- A retained side classification bounds all three original face distances on the chosen side. -/
theorem side_half_distances (box : Box) (proper : box.Proper) (side : Fin 4)
    (face : CoordinateTriangle) (sign : Bool)
    (bounds : AffineCut.InHalf sign (Corners.sideStart box side) (Corners.sideFinish box side) face) :
    if sign then 0 ≤ sideDistance box side face.first ∧ 0 ≤ sideDistance box side face.second ∧
      0 ≤ sideDistance box side face.third
    else sideDistance box side face.first ≤ 0 ∧ sideDistance box side face.second ≤ 0 ∧
      sideDistance box side face.third ≤ 0 := by
  have pos := sideLength_pos box proper side
  have forward (v : Canonical) (h : 0 ≤ AffineCut.reading true (Corners.sideStart box side)
      (Corners.sideFinish box side) v) : 0 ≤ sideDistance box side v := by
    rw [side_reading] at h
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := sideLength box side) _ pos
    calc
      0 * sideLength box side = 0 := by ring1
      _ ≤ sideLength box side * sideDistance box side v := h
      _ = sideDistance box side v * sideLength box side := by ring1
  have backward (v : Canonical) (h : 0 ≤ AffineCut.reading false (Corners.sideStart box side)
      (Corners.sideFinish box side) v) : sideDistance box side v ≤ 0 := by
    have neg := AffineCut.reading_opposite true (Corners.sideStart box side) (Corners.sideFinish box side) v
    change AffineCut.reading false _ _ _ = -AffineCut.reading true _ _ _ at neg
    rw [neg, side_reading] at h
    have reverse : sideLength box side * sideDistance box side v ≤ 0 := by
      have negated := Arithmetic.neg_le_neg_direct h
      calc
        _ = -(-(sideLength box side * sideDistance box side v)) := by ring1
        _ ≤ -0 := negated
        _ = 0 := by ring1
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := sideLength box side) _ pos
    calc
      sideDistance box side v * sideLength box side = sideLength box side * sideDistance box side v := by ring1
      _ ≤ 0 := reverse
      _ = 0 * sideLength box side := by ring1
  cases sign with
  | false => exact ⟨backward _ bounds.1, backward _ bounds.2.1, backward _ bounds.2.2⟩
  | true => exact ⟨forward _ bounds.1, forward _ bounds.2.1, forward _ bounds.2.2⟩

/-- All three original face vertices lie on the inward side of a box side. -/
abbrev SideInside (box : Box) (side : Fin 4) (face : CoordinateTriangle) : Prop :=
  0 ≤ sideDistance box side face.first ∧ 0 ≤ sideDistance box side face.second ∧
    0 ≤ sideDistance box side face.third

/-- A face misses every point in the strict interior of the original box. -/
abbrev BoxExterior (box : Box) (face : CoordinateTriangle) : Prop :=
  ∀ query : Canonical, box.StrictContains query → ¬ FaceContains face (point query)

/-- A face in the outward half-plane of any original box side misses the strict box. -/
theorem side_outside_exterior (box : Box) (side : Fin 4) (face : CoordinateTriangle)
    (outside : sideDistance box side face.first ≤ 0 ∧ sideDistance box side face.second ≤ 0 ∧
      sideDistance box side face.third ≤ 0) : BoxExterior box face := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side outside
  · intro h
    apply separated_exterior box face
    right; right; left
    exact ⟨Boundary.sub_nonpositive_iff.mp h.1, Boundary.sub_nonpositive_iff.mp h.2.1,
      Boundary.sub_nonpositive_iff.mp h.2.2⟩
  · intro h
    apply separated_exterior box face
    right; left
    exact ⟨Boundary.sub_nonpositive_iff.mp h.1, Boundary.sub_nonpositive_iff.mp h.2.1,
      Boundary.sub_nonpositive_iff.mp h.2.2⟩
  · intro h
    apply separated_exterior box face
    right; right; right
    exact ⟨Boundary.sub_nonpositive_iff.mp h.1, Boundary.sub_nonpositive_iff.mp h.2.1,
      Boundary.sub_nonpositive_iff.mp h.2.2⟩
  · intro h
    apply separated_exterior box face
    left
    exact ⟨Boundary.sub_nonpositive_iff.mp h.1, Boundary.sub_nonpositive_iff.mp h.2.1,
      Boundary.sub_nonpositive_iff.mp h.2.2⟩

/-- A retained proper-box side classification puts a face inside that side or outside the strict box. -/
theorem side_classify (box : Box) (proper : box.Proper) (side : Fin 4) (face : CoordinateTriangle)
    (classified : ∃ sign : Bool,
      AffineCut.InHalf sign (Corners.sideStart box side) (Corners.sideFinish box side) face) :
    SideInside box side face ∨ BoxExterior box face := by
  obtain ⟨sign, bound⟩ := classified
  have distances := side_half_distances box proper side face sign bound
  cases sign with
  | true => exact .inl distances
  | false => exact .inr (side_outside_exterior box side face distances)

/-- The four inward side bounds place every original face vertex in the same closed box. -/
theorem sides_inside_box (box : Box) (face : CoordinateTriangle)
    (bottom : SideInside box 0 face) (right : SideInside box 1 face)
    (top : SideInside box 2 face) (left : SideInside box 3 face) :
    box.Contains face.first ∧ box.Contains face.second ∧ box.Contains face.third := by
  exact ⟨⟨Boundary.sub_nonnegative_iff.mp left.1, Boundary.sub_nonnegative_iff.mp right.1,
      Boundary.sub_nonnegative_iff.mp bottom.1, Boundary.sub_nonnegative_iff.mp top.1⟩,
    ⟨Boundary.sub_nonnegative_iff.mp left.2.1, Boundary.sub_nonnegative_iff.mp right.2.1,
      Boundary.sub_nonnegative_iff.mp bottom.2.1, Boundary.sub_nonnegative_iff.mp top.2.1⟩,
    ⟨Boundary.sub_nonnegative_iff.mp left.2.2, Boundary.sub_nonnegative_iff.mp right.2.2,
      Boundary.sub_nonnegative_iff.mp bottom.2.2, Boundary.sub_nonnegative_iff.mp top.2.2⟩⟩

/-- Each final face of four actual box-line cuts lies in the closed box or misses its strict interior.

The four selected half-planes are inherited through the same cached cuts.
Boundary and degenerate faces are retained, including faces satisfying both alternatives.
-/
theorem LineSequence.classify_box (box : Box) (proper : box.Proper) {faces : List CoordinateTriangle}
    (work : LineSequence (boxLines box) faces) (face : CoordinateTriangle) (member : face ∈ work.leaves) :
    (box.Contains face.first ∧ box.Contains face.second ∧ box.Contains face.third) ∨ BoxExterior box face := by
  have selected (side : Fin 4) : ∃ sign : Bool,
      AffineCut.InHalf sign (Corners.sideStart box side) (Corners.sideFinish box side) face := by
    have lineMember : (Corners.sideStart box side, Corners.sideFinish box side) ∈ boxLines box := by
      refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
        (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) side
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    exact work.all_halves _ lineMember face member
  rcases side_classify box proper 0 face (selected 0) with bottom | exterior
  · rcases side_classify box proper 1 face (selected 1) with right | exterior
    · rcases side_classify box proper 2 face (selected 2) with top | exterior
      · rcases side_classify box proper 3 face (selected 3) with left | exterior
        · exact .inl (sides_inside_box box face bottom right top left)
        · exact .inr exterior
      · exact .inr exterior
    · exact .inr exterior
  · exact .inr exterior

/-- Four original corner witnesses contain every point of the same proper box.

The existing two-face rectangle coverage chooses one original diagonal face;
its three corner witnesses compose into the supplied original triangle.
-/
theorem box_inside_triangle (box : Box) (proper : box.Proper) (triangle : CoordinateTriangle)
    (corners : ∀ i : Fin 4, FaceContains triangle (point (Corners.sideStart box i)))
    (query : Canonical) (inside : box.Contains query) : FaceContains triangle (point query) := by
  have regions := (Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle.coverage box proper rfl
    (point query)).mp inside
  cases regions with
  | inl upper =>
      change LiesOnTriangle (point query) (point (Corners.sideStart box 0))
        (point (Corners.sideStart box 2)) (point (Corners.sideStart box 3)) at upper
      exact LiesOnTriangle.trans upper (corners 0) (corners 2) (corners 3)
  | inr lower =>
      change LiesOnTriangle (point query) (point (Corners.sideStart box 0))
        (point (Corners.sideStart box 1)) (point (Corners.sideStart box 2)) at lower
      exact LiesOnTriangle.trans lower (corners 0) (corners 1) (corners 2)

/-- Locate an actual strict-box point in one retained, vertexwise inside cut occurrence.

The search reuses the final ordered leaves and returns its original first
containing occurrence and computed barycentric weights. The previous
refinement and four original corner witnesses provide coverage, while the
same cuts prove that this occurrence cannot be an exterior one.
-/
def LineSequence.locate_strict (box : Box) (proper : box.Proper) {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (previous : Refinement original faces)
    (work : LineSequence (boxLines box) faces)
    (corners : ∀ i : Fin 4, FaceContains original (point (Corners.sideStart box i)))
    (query : Canonical) (strict : box.StrictContains query) :
    {selected : Location query work.leaves // box.Contains selected.parent.first ∧
      box.Contains selected.parent.second ∧ box.Contains selected.parent.third} := by
  have staged : Refinement original ([] ++ faces ++ []) := by
    simpa only [List.nil_append, List.append_nil] using previous
  have refined : Refinement original work.leaves := by
    simpa only [List.nil_append, List.append_nil] using work.refine [] [] staged
  have originalInside := box_inside_triangle box proper original corners query strict.contains
  let selected := locate query work.leaves ((refined.cover (point query)).mp originalInside)
  have member : selected.parent ∈ work.leaves :=
    Eq.mpr (congrArg (fun list => selected.parent ∈ list) selected.split_eq)
      (Membership.mem_append.mpr (.inr (List.Mem.head _)))
  have classified := work.classify_box box proper selected.parent member
  refine ⟨selected, ?_⟩
  cases classified with
  | inl contained => exact contained
  | inr exterior => exact (exterior query strict selected.weights.contains).elim

set_option genInjectivity false in
/-- A decision for one directed edge in an actual oriented face occurrence.

A found edge retains the actual opposite coordinate and its cyclic face
presentation. Absence excludes every possible opposite coordinate in that face.
-/
inductive EdgeDecision (first last : Canonical) (face : CoordinateTriangle) where
  /-- The original occurrence has the directed edge and the retained third coordinate. -/
  | found (opposite : Canonical) (cycle : CyclicFace face first last opposite)
  /-- No cyclic presentation of this face contains the directed edge. -/
  | absent (reject : ∀ opposite, ¬ CyclicFace face first last opposite)

constructive_injectivity EdgeDecision

/-- Check the three actual cyclic edge occurrences in their original order. -/
@[expose] def edgeDecision (first last : Canonical) (face : CoordinateTriangle) : EdgeDecision first last face := by
  if h : face.first = first ∧ face.second = last then
    apply EdgeDecision.found face.third
    left
    cases face
    cases h.1
    cases h.2
    rfl
  else if h' : face.second = first ∧ face.third = last then
    apply EdgeDecision.found face.first
    right; right
    cases face
    cases h'.1
    cases h'.2
    rfl
  else if h'' : face.third = first ∧ face.first = last then
    apply EdgeDecision.found face.second
    right; left
    cases face
    cases h''.1
    cases h''.2
    rfl
  else
    apply EdgeDecision.absent
    intro opposite cycle
    rcases cycle with same | same | same
    · apply h
      cases same
      exact ⟨rfl, rfl⟩
    · apply h''
      cases same
      exact ⟨rfl, rfl⟩
    · apply h'
      cases same
      exact ⟨rfl, rfl⟩

set_option genInjectivity false in
/-- One selected directed edge occurrence with its original ordered list decomposition. -/
structure EdgeLocation (first last : Canonical) (faces : List CoordinateTriangle) where
  /-- The occurrences preceding the selected face. -/ before : List CoordinateTriangle
  /-- The selected original face occurrence. -/ face : CoordinateTriangle
  /-- The occurrences following the selected face. -/ after : List CoordinateTriangle
  /-- The same input list is retained without reordering occurrences. -/ split_eq : faces = before ++ face :: after
  /-- The third coordinate of the selected cyclic occurrence. -/ opposite : Canonical
  /-- The original face has the selected directed edge and opposite coordinate. -/
  cycle : CyclicFace face first last opposite

constructive_injectivity EdgeLocation

/-- The bounded original face-list position of a selected directed edge. -/
@[expose] def EdgeLocation.faceIndex {first last : Canonical} {faces : List CoordinateTriangle}
    (selected : EdgeLocation first last faces) : Fin faces.length :=
  ⟨selected.before.length, by
    have lengths := congrArg List.length selected.split_eq
    rw [lengths, Append.length_append]
    exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)⟩

/-- The original face index is the length of the retained preceding list. -/
theorem EdgeLocation.faceIndex_value {first last : Canonical} {faces : List CoordinateTriangle}
    (location : EdgeLocation first last faces) : location.faceIndex.val = location.before.length := (rfl)

/-- Transporting an edge location across equal face lists preserves its original natural index. -/
theorem EdgeLocation.reindex_facePosition {first last : Canonical} {faces other : List CoordinateTriangle}
    (same : faces = other) (edge : EdgeLocation first last other) :
    (Eq.mpr (congrArg (EdgeLocation first last) same) edge).faceIndex.val = edge.faceIndex.val := by
  cases same
  rfl

/-- Transport an edge occurrence across equal ordered endpoint coordinates. -/
def EdgeLocation.reendpoint {faces : List CoordinateTriangle} {old new : Canonical × Canonical}
    (same : old = new) (edge : EdgeLocation old.1 old.2 faces) : EdgeLocation new.1 new.2 faces :=
  Eq.mp (congrArg (fun ends : Canonical × Canonical => EdgeLocation ends.1 ends.2 faces) same) edge

/-- Equal endpoint transport retains the same original face occurrence. -/
theorem EdgeLocation.reendpoint_faceIndex {faces : List CoordinateTriangle} {old new : Canonical × Canonical}
    (same : old = new) (edge : EdgeLocation old.1 old.2 faces) :
    (edge.reendpoint same).faceIndex = edge.faceIndex := by
  cases same
  rfl

/-- Two different cyclic side presentations can give the same edge location.

For a face whose three coordinates coincide, the first-to-second and
second-to-third presentations have identical stored data: their only
difference lies in the erased `CyclicFace` proof. Consequently an
`EdgeLocation` alone cannot recover the original side index.
-/
theorem EdgeLocation.collapsed_sides (vertex : Canonical) :
    (⟨[], ⟨vertex, vertex, vertex⟩, [], rfl, vertex, .inl rfl⟩ :
      EdgeLocation vertex vertex [⟨vertex, vertex, vertex⟩]) =
    ⟨[], ⟨vertex, vertex, vertex⟩, [], rfl, vertex, .inr (.inr rfl)⟩ := (rfl)

/-- Retain the same directed occurrence when faces are appended after its list. -/
@[expose] def EdgeLocation.append {first last : Canonical} {faces : List CoordinateTriangle}
    (selected : EdgeLocation first last faces) (following : List CoordinateTriangle) :
    EdgeLocation first last (faces ++ following) := by
  have split : faces ++ following = selected.before ++ (selected.face :: (selected.after ++ following)) := by
    calc
      _ = (selected.before ++ selected.face :: selected.after) ++ following :=
        congrArg (fun value => value ++ following) selected.split_eq
      _ = _ := List.append_assoc selected.before (selected.face :: selected.after) following
  exact ⟨selected.before, selected.face, selected.after ++ following, split, selected.opposite, selected.cycle⟩

/-- Retain the same directed occurrence when faces are prepended to its list. -/
@[expose] def EdgeLocation.prepend {first last : Canonical} {faces : List CoordinateTriangle}
    (selected : EdgeLocation first last faces) (preceding : List CoordinateTriangle) :
    EdgeLocation first last (preceding ++ faces) := by
  have split : preceding ++ faces = (preceding ++ selected.before) ++ selected.face :: selected.after := by
    calc
      _ = preceding ++ (selected.before ++ selected.face :: selected.after) :=
        congrArg (fun value => preceding ++ value) selected.split_eq
      _ = _ := (List.append_assoc preceding selected.before (selected.face :: selected.after)).symm
  exact ⟨preceding ++ selected.before, selected.face, selected.after, split, selected.opposite, selected.cycle⟩

set_option genInjectivity false in
/-- A selected original occurrence and its actual cached work inside one line-cut traversal.

The constructors follow the retained traversal, so repeated equal faces are
still distinct occurrences and the selected cache is not recomputed.
-/
inductive LineCuts.Entry {first last : Canonical} (face : CoordinateTriangle)
    (cut : AffineCut.Cut first last face)
    (localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}) :
    {faces : List CoordinateTriangle} → LineCuts first last faces → Type where
  /-- Select the head's original face and its stored local cut. -/
  | here {rest : List CoordinateTriangle} (tail : LineCuts first last rest) :
      Entry face cut localWork (.cons cut localWork tail)
  /-- Retain one preceding occurrence and select a later original entry. -/
  | later {other : CoordinateTriangle} {rest : List CoordinateTriangle}
      (otherCut : AffineCut.Cut first last other)
      (otherWork : {value : Σ leaves, Refinement other leaves // value = cutFace otherCut})
      {tail : LineCuts first last rest} (entry : Entry face cut localWork tail) :
      Entry face cut localWork (.cons otherCut otherWork tail)

constructive_injectivity LineCuts.Entry

/-- Read the zero-based position of the selected original occurrence. -/
@[expose] def LineCuts.Entry.index {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) : Nat :=
  match entry with
  | .here _ => 0
  | .later _ _ entry => Nat.succ entry.index

/-- The selected original position is bounded by the same input list. -/
theorem LineCuts.Entry.index_lt {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) : entry.index < faces.length := by
  induction entry with
  | here => exact Nat.zero_lt_succ _
  | later _ _ _ ih => exact Nat.succ_lt_succ ih

/-- The bounded original position reads the same selected face occurrence. -/
theorem LineCuts.Entry.face_at {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) : faces[entry.index]'entry.index_lt = face := by
  induction entry with
  | here => rfl
  | later _ _ _ ih => exact ih

set_option genInjectivity false in
/-- The original indexed selection returned by a retained line-cut traversal. -/
structure LineCuts.Selection {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (index : Fin faces.length) where
  /-- The original face occurrence at the selected index. -/
  face : CoordinateTriangle
  /-- The cached affine cut for the selected face occurrence. -/
  cut : AffineCut.Cut first last face
  /-- The local refinement work for that cached cut. -/
  localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}
  /-- The retained line-cut entry path at the selected index. -/
  entry : LineCuts.Entry face cut localWork work
  /-- The entry path selects the requested zero-based input index. -/
  index_eq : entry.index = index.val

/-- Select the actual cached entry at one original finite index.

The returned path proves the same zero-based index in the input traversal.
It follows the stored entries and does not rerun classification or refinement.
-/
@[expose] def LineCuts.select {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : (index : Fin faces.length) → work.Selection index :=
  match work with
  | .nil => fun index => Fin.elim0 index
  | @LineCuts.cons _ _ face rest cut localWork tail =>
      Fin.cases ⟨face, cut, localWork, .here tail, rfl⟩ (fun index =>
        let ⟨selectedFace, selectedCut, selectedWork, entry, position⟩ := tail.select index
        ⟨selectedFace, selectedCut, selectedWork, .later cut localWork entry, congrArg Nat.succ position⟩)
termination_by structural work

/-- Indexed selection returns the face at that same original list position. -/
theorem LineCuts.select_face {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (index : Fin faces.length) :
    (work.select index).face = faces[index.val]'index.isLt := by
  let selected := work.select index
  have reading := selected.entry.face_at
  have same : (⟨selected.entry.index, selected.entry.index_lt⟩ : Fin faces.length) = index :=
    Fin.ext selected.index_eq
  exact reading.symm.trans (congrArg (fun position : Fin faces.length => faces[position.val]'position.isLt) same)

/-- Selecting an entry's original index recovers that exact retained cut and entry path. -/
theorem LineCuts.Entry.select_index {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) :
    work.select ⟨entry.index, entry.index_lt⟩ = ⟨face, cut, localWork, entry, rfl⟩ := by
  induction entry with
  | here tail => rfl
  | later otherCut otherWork entry ih =>
      change (LineCuts.cons otherCut otherWork _).select (Fin.succ ⟨entry.index, entry.index_lt⟩) = _
      simp only [LineCuts.select, Fin.cases_succ]
      rw [ih]
      rfl

/-- Lift one selected cached child edge through the exact ordered traversal output.

The local position, preceding cached leaves and following cached leaves are
preserved. No membership search or cut calculation is repeated.
-/
@[expose] def LineCuts.Entry.liftEdge {first last a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (selected : EdgeLocation a b localWork.val.1) :
    EdgeLocation a b work.leaves :=
  match entry with
  | .here tail => selected.append tail.leaves
  | .later _ otherWork entry => (entry.liftEdge selected).prepend otherWork.val.1

/-- Lifting an edge retains its actual selected face and opposite coordinate. -/
theorem LineCuts.Entry.liftEdge_same {first last a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (selected : EdgeLocation a b localWork.val.1) :
    (entry.liftEdge selected).face = selected.face ∧
      (entry.liftEdge selected).opposite = selected.opposite := by
  induction entry with
  | here => exact ⟨rfl, rfl⟩
  | later _ _ _ ih => exact ih

/-- Embed a local cached leaf at its exact position in the complete ordered cut output.

The entry path shifts by the lengths of the preceding cached leaf lists.
The result reads the original local leaf, without searching for equal faces.
-/
@[expose] def LineCuts.Entry.liftLeaf {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (index : Fin localWork.val.1.length) :
    {position : Fin work.leaves.length //
      work.leaves[position.val]'position.isLt = localWork.val.1[index.val]'index.isLt} :=
  match entry with
  | .here tail => by
      have bound : index.val < (localWork.val.1 ++ tail.leaves).length := by
        rw [Append.length_append]
        exact Nat.lt_of_lt_of_le index.isLt (Nat.le_add_right _ _)
      exact ⟨⟨index.val, bound⟩,
        Append.getElem_append_left localWork.val.1 tail.leaves index.val index.isLt bound⟩
  | .later _ otherWork entry => by
      let retained := entry.liftLeaf index
      refine ⟨⟨otherWork.val.1.length + retained.val.val, ?_⟩, ?_⟩
      · change otherWork.val.1.length + retained.val.val < (otherWork.val.1 ++ _).length
        rw [Append.length_append]
        exact Nat.add_lt_add_left retained.val.isLt _
      · exact (Append.getElem_append_right otherWork.val.1 _ retained.val.val retained.val.isLt _).trans
          retained.property

/-- Lifting preserves distinct local positions even when their face values coincide. -/
theorem LineCuts.Entry.liftLeaf_injective {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) :
    Function.Injective (fun index : Fin localWork.val.1.length => (entry.liftLeaf index).val) := by
  induction entry with
  | here _ =>
      intro first last same
      have values := congrArg (fun position => position.val) same
      change first.val = last.val at values
      exact Fin.ext values
  | later _ _ _ ih =>
      intro first last same
      apply ih
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg Fin.val same)

/-- Equal lifted leaf positions come from the same original cut-entry occurrence.

Each entry's local leaves occupy a distinct interval of the retained ordered
output. The proof compares original indices, including when faces coincide.
-/
theorem LineCuts.Entry.liftLeaf_sameEntry {first last : Canonical}
    {firstFace lastFace : CoordinateTriangle} {firstCut : AffineCut.Cut first last firstFace}
    {lastCut : AffineCut.Cut first last lastFace}
    {firstWork : {value : Σ leaves, Refinement firstFace leaves // value = cutFace firstCut}}
    {lastWork : {value : Σ leaves, Refinement lastFace leaves // value = cutFace lastCut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (firstEntry : LineCuts.Entry firstFace firstCut firstWork work)
    (lastEntry : LineCuts.Entry lastFace lastCut lastWork work)
    (firstIndex : Fin firstWork.val.1.length) (lastIndex : Fin lastWork.val.1.length)
    (same : (firstEntry.liftLeaf firstIndex).val = (lastEntry.liftLeaf lastIndex).val) :
    firstEntry.index = lastEntry.index := by
  induction firstEntry generalizing lastFace lastCut lastWork with
  | here tail =>
      cases lastEntry with
      | here => rfl
      | later otherCut otherWork otherEntry =>
          have values : firstIndex.val = firstWork.val.1.length + (otherEntry.liftLeaf lastIndex).val.val :=
            congrArg Fin.val same
          have bound : firstWork.val.1.length ≤ firstIndex.val := by
            rw [values]
            exact Nat.le_add_right _ _
          exact (Nat.not_le_of_gt firstIndex.isLt bound).elim
  | later otherCut otherWork firstEntry ih =>
      cases lastEntry with
      | here =>
          have values : otherWork.val.1.length + (firstEntry.liftLeaf firstIndex).val.val = lastIndex.val :=
            congrArg Fin.val same
          have bound : otherWork.val.1.length ≤ lastIndex.val := by
            rw [← values]
            exact Nat.le_add_right _ _
          exact (Nat.not_le_of_gt lastIndex.isLt bound).elim
      | later _ _ lastEntry =>
          apply congrArg Nat.succ
          apply ih lastEntry lastIndex
          apply Fin.ext
          exact Nat.add_left_cancel (congrArg Fin.val same)

/-- Distinct original entries have disjoint lifted leaf-position ranges. -/
theorem LineCuts.Entry.liftLeaf_disjoint {first last : Canonical}
    {firstFace lastFace : CoordinateTriangle} {firstCut : AffineCut.Cut first last firstFace}
    {lastCut : AffineCut.Cut first last lastFace}
    {firstWork : {value : Σ leaves, Refinement firstFace leaves // value = cutFace firstCut}}
    {lastWork : {value : Σ leaves, Refinement lastFace leaves // value = cutFace lastCut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (firstEntry : LineCuts.Entry firstFace firstCut firstWork work)
    (lastEntry : LineCuts.Entry lastFace lastCut lastWork work)
    (different : firstEntry.index ≠ lastEntry.index)
    (firstIndex : Fin firstWork.val.1.length) (lastIndex : Fin lastWork.val.1.length) :
    (firstEntry.liftLeaf firstIndex).val ≠ (lastEntry.liftLeaf lastIndex).val := by
  intro same
  exact different (firstEntry.liftLeaf_sameEntry lastEntry firstIndex lastIndex same)

/-- Select the retained cut entry and local cached leaf at an output occurrence.

The bounded output position is split against each actual cached leaf block.
The returned entry path and local position lift to the original output index;
equal face coordinates do not affect the selection.
-/
def LineCuts.selectOutput {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : (position : Fin work.leaves.length) →
    Σ (face : CoordinateTriangle) (cut : AffineCut.Cut first last face)
      (localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut})
      (entry : LineCuts.Entry face cut localWork work),
      {index : Fin localWork.val.1.length // (entry.liftLeaf index).val = position} :=
  match work with
  | .nil => fun position => Fin.elim0 position
  | @LineCuts.cons _ _ face rest cut localWork tail => fun position => by
      have positionBound : position.val < localWork.val.1.length + tail.leaves.length := by
        have bound := position.isLt
        change position.val < (localWork.val.1 ++ tail.leaves).length at bound
        rw [Append.length_append] at bound
        exact bound
      if below : position.val < localWork.val.1.length then
        exact ⟨face, cut, localWork, .here tail, ⟨⟨position.val, below⟩, Fin.ext rfl⟩⟩
      else
        have preceding : localWork.val.1.length ≤ position.val := Nat.le_of_not_lt below
        have remaining : position.val - localWork.val.1.length < tail.leaves.length :=
          Purelib.Data.Nat.Subtraction.sub_lt_left_of_lt_add preceding positionBound
        let selected := tail.selectOutput ⟨position.val - localWork.val.1.length, remaining⟩
        refine ⟨selected.1, selected.2.1, selected.2.2.1,
          .later cut localWork selected.2.2.2.1, ⟨selected.2.2.2.2.val, ?_⟩⟩
        apply Fin.ext
        change localWork.val.1.length +
          (selected.2.2.2.1.liftLeaf selected.2.2.2.2.val).val.val = position.val
        rw [congrArg Fin.val selected.2.2.2.2.property]
        exact Purelib.Data.Nat.Subtraction.add_sub_of_le preceding
termination_by structural work

/-- The edge lift and leaf-index lift select the same original output face occurrence. -/
theorem LineCuts.Entry.liftEdge_faceIndex {first last a b : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (selected : EdgeLocation a b localWork.val.1) :
    (entry.liftEdge selected).faceIndex = (entry.liftLeaf selected.faceIndex).val := by
  apply Fin.ext
  induction entry with
  | here _ => rfl
  | later _ otherWork _ ih =>
      change (otherWork.val.1 ++ _).length = otherWork.val.1.length + _
      rw [Append.length_append]
      exact congrArg (fun index => otherWork.val.1.length + index) ih

/-- Lifting an edge after equal-endpoint transport retains the lifted face occurrence. -/
theorem LineCuts.Entry.liftEdge_reendpoint_faceIndex {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) {old new : Canonical × Canonical}
    (same : old = new) (edge : EdgeLocation old.1 old.2 localWork.val.1) :
    (entry.liftEdge (edge.reendpoint same)).faceIndex = (entry.liftEdge edge).faceIndex := by
  exact (entry.liftEdge_faceIndex _).trans
    ((congrArg (fun index => (entry.liftLeaf index).val) (edge.reendpoint_faceIndex same)).trans
      (entry.liftEdge_faceIndex edge).symm)

/-- The retained crossing patch accounts for every indexed child-edge occurrence.

The actual patch's triangle incidence projects to the three original child
faces, its five ordered original boundary edges, and both orientations of
the two original seams. The five indexed slots remain distinct even when
their cached coordinates coincide.
-/
theorem crossingPatch_incidence {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex) :
    EdgeReordering ([TriangleCut.faces 0, TriangleCut.faces 1, TriangleCut.faces 2].flatMap
      OrientedTriangle.boundary) (TriangleCut.boundary ++ pairedEdgeOccurrences [⟨1, 4⟩, ⟨3, 1⟩]) := by
  have mapped := VertexSewing.EdgeReordering.map cached.patch.vertexLabels cached.patch.incidence
  rw [Map.map_append, VertexSewing.pairedEdgeOccurrences_map,
    ← SewingProjection.triangleBoundaries_map, cached.patch_triangles, cached.patch_boundary] at mapped
  have seams : cached.patch.seams.map (VertexSewing.OrientedEdge.map cached.patch.vertexLabels) =
      [⟨1, 4⟩, ⟨3, 1⟩] := by
    rw [cached.patch_eq]
    exact TriangleCut.seams_eq
  rw [seams] at mapped
  exact mapped

/-- Every indexed child edge is an original boundary occurrence or one of the retained seam occurrences.

This is a membership consequence of the full occurrence reordering, before
any coordinate projection can identify distinct original cut slots.
-/
theorem crossingPatch_edge_case {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex)
    (edge : OrientedEdge 5)
    (member : edge ∈ [TriangleCut.faces 0, TriangleCut.faces 1, TriangleCut.faces 2].flatMap
      OrientedTriangle.boundary) :
    edge ∈ TriangleCut.boundary ∨ edge ∈ pairedEdgeOccurrences [⟨1, 4⟩, ⟨3, 1⟩] :=
  Membership.mem_append.mp ((SewingProjection.EdgeReordering.mem_iff (crossingPatch_incidence cached) edge).mp member)

/-- The literal source occurrence of one oriented side of a cached crossing child.

The face index uses the crossing cache's original child order, and the side
index is its starting corner. Both indices survive coordinate coincidences.
-/
@[expose] def crossingChildSource (child side : Fin 3) :
    SewnPrimitiveContacts.SourceEdge 3 :=
  ⟨child, side, Fin.cases 1 (Fin.cases 2 (Fin.cases 0 Fin.elim0)) side⟩

/-- The selected source retains its exact child and side indices. -/
theorem crossingChildSource_indices (child side : Fin 3) :
    (crossingChildSource child side).source = child ∧
      (crossingChildSource child side).first = side := ⟨rfl, rfl⟩

/-- Equal crossing sources have the same original child and side indices. -/
theorem crossingChildSource_injective : Function.Injective
    (fun indices : Fin 3 × Fin 3 => crossingChildSource indices.1 indices.2) := by
  intro first second same
  have child := congrArg SewnPrimitiveContacts.SourceEdge.source same
  have side := congrArg SewnPrimitiveContacts.SourceEdge.first same
  exact Prod.ext child side

/-- The five indexed perimeter sides are the cached patch's original source occurrences. -/
theorem crossingChildSource_perimeter :
    [crossingChildSource 0 2, crossingChildSource 0 0, crossingChildSource 1 0,
      crossingChildSource 1 1, crossingChildSource 2 1] = TriangleCut.sources := (rfl)

/-- The four indexed internal sides are the cached patch's two original seam pairs. -/
theorem crossingChildSource_seams :
    [(crossingChildSource 0 1, crossingChildSource 2 2),
      (crossingChildSource 1 2, crossingChildSource 2 0)] =
      [TriangleCut.seamSources 0, TriangleCut.seamSources 1] := (rfl)

/-- Select one of the five original indexed perimeter occurrences of a crossing. -/
def crossingBoundarySource (index : Fin 5) : SewnPrimitiveContacts.SourceEdge 3 :=
  TriangleCut.sources[index.val]'(by change index.val < 5; exact index.isLt)

set_option genInjectivity false in
/-- Classification of one indexed crossing child side in the original patch.

The perimeter index names an occurrence in the patch boundary; a seam index
and direction select one of the two distinct source occurrences of that seam.
-/
inductive CrossingChildClass (child side : Fin 3) where
  /-- This is the indicated original perimeter occurrence. -/
  | boundary (index : Fin 5) (same : crossingChildSource child side = crossingBoundarySource index)
  /-- This is the first occurrence of the indicated internal seam. -/
  | seamFirst (index : Fin 2) (same : crossingChildSource child side = (TriangleCut.seamSources index).1)
  /-- This is the second occurrence of the indicated internal seam. -/
  | seamSecond (index : Fin 2) (same : crossingChildSource child side = (TriangleCut.seamSources index).2)

constructive_injectivity CrossingChildClass

/-- Classify all nine original child-side occurrences without comparing coordinates. -/
def classifyCrossingChild (child side : Fin 3) : CrossingChildClass child side := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) child
  · exact Fin.cases (.boundary 1 rfl) (Fin.cases (.seamFirst 0 rfl)
      (Fin.cases (.boundary 0 rfl) (fun empty => Fin.elim0 empty))) side
  · exact Fin.cases (.boundary 2 rfl) (Fin.cases (.boundary 3 rfl)
      (Fin.cases (.seamFirst 1 rfl) (fun empty => Fin.elim0 empty))) side
  · exact Fin.cases (.seamSecond 1 rfl) (Fin.cases (.boundary 4 rfl)
      (Fin.cases (.seamSecond 0 rfl) (fun empty => Fin.elim0 empty))) side

/-- Read one oriented side of a coordinate triangle in its original cyclic order. -/
@[expose] def coordinateSide (face : CoordinateTriangle) (side : Fin 3) : Canonical × Canonical :=
  Fin.cases (face.first, face.second) (Fin.cases (face.second, face.third)
    (Fin.cases (face.third, face.first) Fin.elim0)) side

/-- Read the opposite coordinate of one indexed oriented triangle side. -/
@[expose] def coordinateOpposite (face : CoordinateTriangle) (side : Fin 3) : Canonical :=
  Fin.cases face.third (Fin.cases face.first (Fin.cases face.second Fin.elim0)) side

/-- The original indexed side and its opposite coordinate give a cyclic face presentation. -/
theorem CyclicFace.coordinateSide (face : CoordinateTriangle) (side : Fin 3) :
    CyclicFace face (coordinateSide face side).1 (coordinateSide face side).2 (coordinateOpposite face side) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side
  · exact .inl (by cases face; rfl)
  · exact .inr (.inr (by cases face; rfl))
  · exact .inr (.inl (by cases face; rfl))

/-- Indexed source projection reads the same cached child side, even when coordinates coincide. -/
theorem crossingChildSource_coordinates {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex)
    (child side : Fin 3) :
    coordinateSide (cached.child child) side =
      (cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).start,
        cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).finish) := by
  rw [cached.child_coordinates child]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl

/-- The other retained source of a first seam occurrence has the opposite indexed edge. -/
theorem crossingChildSource_seamFirst_opposite (child side : Fin 3) (index : Fin 2)
    (same : crossingChildSource child side = (TriangleCut.seamSources index).1) :
    (TriangleCut.seamSources index).2.project TriangleCut.faces =
      ((crossingChildSource child side).project TriangleCut.faces).reverse := by
  rw [same]
  exact TriangleCut.seamSources_opposite index

/-- The other retained source of a second seam occurrence has the opposite indexed edge. -/
theorem crossingChildSource_seamSecond_opposite (child side : Fin 3) (index : Fin 2)
    (same : crossingChildSource child side = (TriangleCut.seamSources index).2) :
    (TriangleCut.seamSources index).1.project TriangleCut.faces =
      ((crossingChildSource child side).project TriangleCut.faces).reverse := by
  rw [same, TriangleCut.seamSources_opposite, OrientedEdge.reverse_reverse]

/-- Classify one original child side of a selected entry's actual cached crossing.

The certificate ties the indexed perimeter or seam classification to the
coordinates of the same stored child and crossing slots. It is local to this
entry and does not assert that perimeter slots remain outer boundary sides
after cuts of neighboring faces.
-/
def LineCuts.Entry.classifyCrossingChild {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (_entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child side : Fin 3) :
    let cached := cutCrossingCache cut apex branch
    {_classification : CrossingChildClass child side //
      coordinateSide (cached.child child) side =
        (cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).start,
          cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).finish)} :=
  ⟨BoxRefinement.classifyCrossingChild child side,
    crossingChildSource_coordinates (cutCrossingCache cut apex branch) child side⟩

/-- The position of a cached child in the actual crossing output order. -/
@[expose] def crossingChildOutputIndex (child : Fin 3) : Fin 3 :=
  Fin.cases 1 (Fin.cases 2 (Fin.cases 0 Fin.elim0)) child

/-- The inverse permutation returns the original cached child index. -/
@[expose] def crossingOutputChildIndex (position : Fin 3) : Fin 3 :=
  Fin.cases 2 (Fin.cases 0 (Fin.cases 1 Fin.elim0)) position

/-- Reading a child and then its actual output position preserves its source index. -/
theorem crossingOutputChildIndex_child (child : Fin 3) :
    crossingOutputChildIndex (crossingChildOutputIndex child) = child := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) child <;> rfl

/-- Reading an output position and then its cached child returns that position. -/
theorem crossingChildOutputIndex_output (position : Fin 3) :
    crossingChildOutputIndex (crossingOutputChildIndex position) = position := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) position <;> rfl

/-- The actual ordered crossing leaves read back their original cached child. -/
theorem crossingChildOutputIndex_read {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex)
    (child : Fin 3) :
    let leaves : List CoordinateTriangle := [cached.children.2.2, cached.children.1, cached.children.2.1]
    leaves[(crossingChildOutputIndex child).val]'(crossingChildOutputIndex child).isLt = cached.child child := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) child <;> rfl

/-- Locate a cached crossing child at its exact bounded position in the complete cut output.

The selected entry supplies the retained local leaves and preceding cached
blocks. The source child index is translated using the actual cut output order.
-/
@[expose] def LineCuts.Entry.crossingChildPosition {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child : Fin 3) :
    let cached := cutCrossingCache cut apex branch
    {position : Fin work.leaves.length // work.leaves[position.val]'position.isLt = cached.child child} := by
  let cached := cutCrossingCache cut apex branch
  have same : localWork.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
      (cutFace_crossing_leaves cut apex branch)
  let localIndex : Fin localWork.val.1.length :=
    (crossingChildOutputIndex child).cast (congrArg List.length same).symm
  let retained := entry.liftLeaf localIndex
  have reading : localWork.val.1[localIndex.val]'localIndex.isLt = cached.child child :=
    (getElem_congr same rfl localIndex.isLt).trans (crossingChildOutputIndex_read cached child)
  exact ⟨retained.val, retained.property.trans reading⟩

/-- Distinct cached children occupy distinct positions in the actual cut output. -/
theorem LineCuts.Entry.crossingChildPosition_injective {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    Function.Injective (fun child => (entry.crossingChildPosition apex branch child).val) := by
  let cached := cutCrossingCache cut apex branch
  have leaves : localWork.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
      (cutFace_crossing_leaves cut apex branch)
  intro firstChild lastChild positions
  have localPositions :
      (entry.liftLeaf ((crossingChildOutputIndex firstChild).cast (congrArg List.length leaves).symm)).val =
        (entry.liftLeaf ((crossingChildOutputIndex lastChild).cast (congrArg List.length leaves).symm)).val :=
    positions
  have localSame := entry.liftLeaf_injective localPositions
  have values := congrArg (fun position => position.val) localSame
  change (crossingChildOutputIndex firstChild).val = (crossingChildOutputIndex lastChild).val at values
  have outputSame : crossingChildOutputIndex firstChild = crossingChildOutputIndex lastChild := Fin.ext values
  exact (crossingOutputChildIndex_child firstChild).symm.trans
    ((congrArg crossingOutputChildIndex outputSame).trans (crossingOutputChildIndex_child lastChild))

/-- Locate an indexed cached crossing side in the complete cut output.

The source face is the exact lifted child position, while both original side
corner indices are retained. Equal coordinate values do not merge occurrences.
-/
@[expose] def LineCuts.Entry.crossingOutputSource {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child side : Fin 3) :
    SewnPrimitiveContacts.SourceEdge work.leaves.length :=
  ⟨(entry.crossingChildPosition apex branch child).val, side, (crossingChildSource child side).last⟩

/-- The complete-output source distinguishes every original crossing child and side. -/
theorem LineCuts.Entry.crossingOutputSource_injective {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    Function.Injective (fun indices : Fin 3 × Fin 3 =>
      entry.crossingOutputSource apex branch indices.1 indices.2) := by
  intro firstIndices lastIndices same
  have positions := congrArg SewnPrimitiveContacts.SourceEdge.source same
  have sides := congrArg SewnPrimitiveContacts.SourceEdge.first same
  exact Prod.ext (entry.crossingChildPosition_injective apex branch positions) sides

/-- The complete-output side has the same coordinates as its original cached indexed edge. -/
theorem LineCuts.Entry.crossingOutputSource_coordinates {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child side : Fin 3) :
    let cached := cutCrossingCache cut apex branch
    let source := entry.crossingOutputSource apex branch child side
    coordinateSide (work.leaves[source.source.val]'source.source.isLt) side =
      (cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).start,
        cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).finish) :=
  (congrArg (fun value => coordinateSide value side)
      (entry.crossingChildPosition apex branch child).property).trans
    (crossingChildSource_coordinates (cutCrossingCache cut apex branch) child side)

/-- Read one indexed corner of a coordinate triangle. -/
@[expose] def coordinateCorner (face : CoordinateTriangle) (corner : Fin 3) : Canonical :=
  Fin.cases face.first (Fin.cases face.second (Fin.cases face.third Fin.elim0)) corner

/-- Read both corners of an original source edge from its own indexed face occurrence. -/
@[expose] def sourceCoordinates (faces : List CoordinateTriangle)
    (source : SewnPrimitiveContacts.SourceEdge faces.length) : Canonical × Canonical :=
  let face := faces[source.source.val]'source.source.isLt
  (coordinateCorner face source.first, coordinateCorner face source.last)

/-- The original single triangle's indexed oriented boundary occurrence at a given side. -/
@[expose] def originalBoundarySource (triangle : CoordinateTriangle) (side : Fin 3) :
    SewnPrimitiveContacts.SourceEdge [triangle].length :=
  ⟨0, side, Fin.cases 1 (Fin.cases 2 (Fin.cases 0 Fin.elim0)) side⟩

/-- An indexed source edge whose corner indices form one original oriented face side. -/
abbrev IndexedSide (faces : List CoordinateTriangle) :=
  {source : SewnPrimitiveContacts.SourceEdge faces.length //
    source.last = (crossingChildSource 0 source.first).last}

/-- The source coordinates of a certified indexed side read that side of its original face. -/
theorem IndexedSide.coordinates {faces : List CoordinateTriangle} (side : IndexedSide faces) :
    sourceCoordinates faces side.val =
      coordinateSide (faces[side.val.source.val]'side.val.source.isLt) side.val.first := by
  unfold sourceCoordinates
  rw [side.property]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side.val.first <;> rfl

/-- Retain one original single-triangle boundary side with its cyclic-corner certificate. -/
@[expose] def originalBoundarySide (triangle : CoordinateTriangle) (side : Fin 3) : IndexedSide [triangle] :=
  ⟨originalBoundarySource triangle side, rfl⟩

/-- Cyclic indexed sides are determined by their original face and first corner indices. -/
theorem indexedSide_eq_of_indices {faces : List CoordinateTriangle} (left right : IndexedSide faces)
    (sameFace : left.val.source = right.val.source) (sameFirst : left.val.first = right.val.first) :
    left.val = right.val := by
  have sameLast : left.val.last = right.val.last := left.property.trans
    ((congrArg (fun side => (crossingChildSource 0 side).last) sameFirst).trans right.property.symm)
  cases left with
  | mk left leftCyclic =>
    cases right with
    | mk right rightCyclic =>
      cases left with
      | mk leftFace leftFirst leftLast =>
        cases right with
        | mk rightFace rightFirst rightLast =>
          cases sameFace
          cases sameFirst
          cases sameLast
          rfl

/-- The original boundary's three side occurrences remain distinct under coordinate coincidences. -/
theorem originalBoundarySource_injective (triangle : CoordinateTriangle) :
    Function.Injective (originalBoundarySource triangle) := by
  intro first last same
  exact congrArg SewnPrimitiveContacts.SourceEdge.first same

/-- Each original boundary source reads the corresponding oriented coordinate side. -/
theorem originalBoundarySource_coordinates (triangle : CoordinateTriangle) (side : Fin 3) :
    sourceCoordinates [triangle] (originalBoundarySource triangle side) = coordinateSide triangle side := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl

/-- Locate an original oriented side after the specified cyclic rotation of its triangle. -/
@[expose] def rotatedSideIndex (turn side : Fin 3) : Fin 3 :=
  Fin.cases side
    (Fin.cases (Fin.cases 2 (Fin.cases 0 (Fin.cases 1 Fin.elim0)) side)
      (Fin.cases (Fin.cases 1 (Fin.cases 2 (Fin.cases 0 Fin.elim0)) side) Fin.elim0)) turn

/-- The rotated side index retains the same original corner occurrence. -/
theorem rotatedSideIndex_original (turn side : Fin 3) :
    AffineCut.cornerIndex turn (rotatedSideIndex turn side) = side := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) turn <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl

/-- Mapping a rotated side back to the original side and rotating again preserves its index. -/
theorem rotatedSideIndex_cornerIndex (turn side : Fin 3) :
    rotatedSideIndex turn (AffineCut.cornerIndex turn side) = side := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) turn <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl

/-- Cyclic rotation preserves the selected original oriented side's coordinates. -/
theorem rotatedSideIndex_coordinates (triangle : CoordinateTriangle) (turn side : Fin 3) :
    coordinateSide (AffineCut.rotate triangle turn) (rotatedSideIndex turn side) = coordinateSide triangle side := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) turn <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl

/-- Reading the lifted source edge recovers the cached crossing's indexed coordinates. -/
theorem LineCuts.Entry.crossingOutputSource_read {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child side : Fin 3) :
    let cached := cutCrossingCache cut apex branch
    sourceCoordinates work.leaves (entry.crossingOutputSource apex branch child side) =
      (cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).start,
        cached.coordinate ((crossingChildSource child side).project TriangleCut.faces).finish) := by
  have same : sourceCoordinates work.leaves (entry.crossingOutputSource apex branch child side) =
      coordinateSide (work.leaves[(entry.crossingChildPosition apex branch child).val.val]'
        (entry.crossingChildPosition apex branch child).val.isLt) side := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl
  exact same.trans (entry.crossingOutputSource_coordinates apex branch child side)

/-- The indexed output of one crossing child is an oriented side of its actual output face. -/
@[expose] def LineCuts.Entry.crossingOutputSide {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child side : Fin 3) : IndexedSide work.leaves :=
  ⟨entry.crossingOutputSource apex branch child side, rfl⟩

/-- The ordered child and side indices along each side of a rotated crossing parent. -/
@[expose] def crossingSideChildren (side : Fin 3) : List (Fin 3 × Fin 3) :=
  Fin.cases [(0, 0), (1, 0)] (Fin.cases [(1, 1)] (Fin.cases [(2, 1), (0, 2)] Fin.elim0)) side

/-- Retain the certified indexed sides descending from one rotated parent side of this crossing. -/
@[expose] def LineCuts.Entry.crossingSideIndexed {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3) :
    List (IndexedSide work.leaves) :=
  (crossingSideChildren side).map (fun indices => entry.crossingOutputSide apex branch indices.1 indices.2)

/-- Read the original source edges of the same indexed crossing-side descendants. -/
@[expose] def LineCuts.Entry.crossingSideSources {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3) :
    List (SewnPrimitiveContacts.SourceEdge work.leaves.length) :=
  (entry.crossingSideIndexed apex branch side).map Subtype.val

/-- Read the ordered cached-coordinate descendants of each rotated crossing side.

The two split sides retain both endpoint cases, including zero-length
descendants; the opposite side remains one whole occurrence.
-/
theorem LineCuts.Entry.crossingSideSources_coordinates {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3) :
    let cached := cutCrossingCache cut apex branch
    (entry.crossingSideSources apex branch side).map (sourceCoordinates work.leaves) =
      Fin.cases [(cached.original.first, cached.point 0), (cached.point 0, cached.original.second)]
        (Fin.cases [(cached.original.second, cached.original.third)]
          (Fin.cases [(cached.original.third, cached.point 1), (cached.point 1, cached.original.first)]
            Fin.elim0)) side := by
  let cached := cutCrossingCache cut apex branch
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side
  · change [sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 0 0),
      sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 1 0)] = _
    rw [entry.crossingOutputSource_read apex branch 0 0, entry.crossingOutputSource_read apex branch 1 0,
      cached.point_zero]
    rfl
  · change [sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 1 1)] = _
    rw [entry.crossingOutputSource_read apex branch 1 1]
    rfl
  · change [sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 2 1),
      sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 0 2)] = _
    rw [entry.crossingOutputSource_read apex branch 2 1, entry.crossingOutputSource_read apex branch 0 2,
      cached.point_one]
    rfl

/-- Descendants of a side indexed in the unrotated original parent occurrence. -/
@[expose] def LineCuts.Entry.originalSideCrossingSources {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3) :
    List (SewnPrimitiveContacts.SourceEdge work.leaves.length) :=
  entry.crossingSideSources apex branch (rotatedSideIndex apex.1 side)

/-- The cached rotated side reads the original input face's same indexed side. -/
theorem LineCuts.Entry.originalSideCrossing_coordinates {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (_entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3) :
    coordinateSide (cutCrossingCache cut apex branch).original (rotatedSideIndex apex.1 side) =
      coordinateSide face side := by
  rw [(cutCrossingCache cut apex branch).original_eq, rotatedSideIndex_coordinates, cut.original_eq]

/-- Retain an original indexed side through an actual whole-leaf cut entry. -/
@[expose] def LineCuts.Entry.wholeSideSource {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (whole : (cutFace cut).1 = [face]) (side : Fin 3) :
    SewnPrimitiveContacts.SourceEdge work.leaves.length := by
  have same : localWork.val.1 = [face] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans whole
  let localIndex : Fin localWork.val.1.length :=
    (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).cast (congrArg List.length same).symm
  exact ⟨(entry.liftLeaf localIndex).val, side, (originalBoundarySource face side).last⟩

/-- The whole-leaf source reads the same oriented side of the original input face. -/
theorem LineCuts.Entry.wholeSideSource_coordinates {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (whole : (cutFace cut).1 = [face]) (side : Fin 3) :
    sourceCoordinates work.leaves (entry.wholeSideSource whole side) = coordinateSide face side := by
  have same : localWork.val.1 = [face] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans whole
  let localIndex : Fin localWork.val.1.length :=
    (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).cast (congrArg List.length same).symm
  have localReading : localWork.val.1[localIndex.val]'localIndex.isLt = face :=
    getElem_congr same rfl localIndex.isLt
  have outputReading : work.leaves[(entry.wholeSideSource whole side).source.val]'
      (entry.wholeSideSource whole side).source.isLt = face :=
    (entry.liftLeaf localIndex).property.trans localReading
  have sideReading : sourceCoordinates work.leaves (entry.wholeSideSource whole side) =
      coordinateSide (work.leaves[(entry.wholeSideSource whole side).source.val]'
        (entry.wholeSideSource whole side).source.isLt) side := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl
  exact sideReading.trans (congrArg (fun value => coordinateSide value side) outputReading)

set_option genInjectivity false in
/-- The actual whole or crossing branch used to follow one indexed side through a cut entry. -/
inductive LineCuts.Entry.SideTrace {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) where
  /-- An on-line or one-sided cut retains the parent as one whole leaf. -/
  | whole (same : (cutFace cut).1 = [face]) (sign : Bool)
      (half : AffineCut.InHalf sign first last cut.original) : SideTrace entry side
  /-- A crossing retains the exact apex and classification selecting its stored cache. -/
  | crossing (apex : AffineCut.Apex first last cut.original)
      (branch : cut.classification = .inr (.inr apex)) : SideTrace entry side

constructive_injectivity LineCuts.Entry.SideTrace

/-- Retain a cut branch while changing its containing traversal and indexed side. -/
@[expose] def LineCuts.Entry.SideTrace.retarget {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces otherFaces : List CoordinateTriangle} {work : LineCuts first last faces}
    {otherWork : LineCuts first last otherFaces} {entry : LineCuts.Entry face cut localWork work}
    {side : Fin 3} (trace : entry.SideTrace side)
    (other : LineCuts.Entry face cut localWork otherWork) (otherSide : Fin 3) : other.SideTrace otherSide :=
  match trace with
  | .whole same sign half => .whole same sign half
  | .crossing apex branch => .crossing apex branch

/-- Select the actual retained cut branch once, independently of a side index. -/
@[expose] def LineCuts.Entry.sideBranch {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) : entry.SideTrace 0 :=
  match branch : cut.classification with
  | .inl onLine => .whole (cutFace_onLine_leaves cut onLine branch) true (by
      change 0 ≤ AffineCut.reading true first last cut.original.first ∧
        0 ≤ AffineCut.reading true first last cut.original.second ∧
        0 ≤ AffineCut.reading true first last cut.original.third
      rw [AffineCut.level_zero onLine.property.1, AffineCut.level_zero onLine.property.2.1,
        AffineCut.level_zero onLine.property.2.2]
      exact ⟨le_refl _, le_refl _, le_refl _⟩)
  | .inr (.inl oneSide) => .whole (cutFace_oneSide_leaves cut oneSide branch) oneSide.val oneSide.property.1
  | .inr (.inr apex) => .crossing apex branch

/-- Retain the selected cut branch at the given original indexed side. -/
@[expose] def LineCuts.Entry.sideTrace {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) : entry.SideTrace side :=
  entry.sideBranch.retarget entry side

/-- Read the ordered indexed children from the same retained side trace. -/
@[expose] def LineCuts.Entry.SideTrace.sources {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    {entry : LineCuts.Entry face cut localWork work} {side : Fin 3} :
    entry.SideTrace side → List (IndexedSide work.leaves)
  | .whole sameLeaves _ _ => [⟨entry.wholeSideSource sameLeaves side, rfl⟩]
  | .crossing apex branch => entry.crossingSideIndexed apex branch (rotatedSideIndex apex.1 side)

/-- A side at this entry's original index reads the selected face's same cyclic side. -/
theorem LineCuts.Entry.indexedSide_coordinates {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : IndexedSide faces)
    (same : entry.index = side.val.source.val) :
    coordinateSide face side.val.first = sourceCoordinates faces side.val := by
  have position : (⟨entry.index, entry.index_lt⟩ : Fin faces.length) = side.val.source := Fin.ext same
  have faceEq : faces[side.val.source.val]'side.val.source.isLt = face :=
    (congrArg (fun index : Fin faces.length => faces[index.val]'index.isLt) position).symm.trans entry.face_at
  exact (side.coordinates.trans (congrArg (fun value => coordinateSide value side.val.first) faceEq)).symm

/-- Trace an original indexed side through its selected actual line-cut entry.

The result reads the same retained whole or crossing trace. Coordinate ties
do not select a different side, and endpoint children are kept in order.
-/
@[expose] def LineCuts.Entry.sideSources {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) : List (IndexedSide work.leaves) :=
  (entry.sideTrace side).sources

/-- The side-source view reads the very same retained branch trace. -/
theorem LineCuts.Entry.sideSources_trace {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) :
    entry.sideSources side = (entry.sideTrace side).sources := (rfl)

/-- An actual crossing side trace retains the descendants of the corresponding rotated side. -/
theorem LineCuts.Entry.sideSources_crossing {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : Fin 3) :
    entry.sideSources side = entry.crossingSideIndexed apex branch (rotatedSideIndex apex.1 side) := by
  unfold LineCuts.Entry.sideSources LineCuts.Entry.sideTrace LineCuts.Entry.sideBranch
  split
  · rename_i onLine same
    cases same.symm.trans branch
  · rename_i oneSide same
    cases same.symm.trans branch
  · rename_i other same
    have equal : other = apex := Sum.inr.inj (Sum.inr.inj (same.symm.trans branch))
    cases equal
    rfl

/-- Every inherited side's face position is lifted from the same retained cut entry. -/
theorem LineCuts.Entry.sideSources_liftedFace {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (parent : Fin 3) (side : IndexedSide work.leaves)
    (member : side ∈ entry.sideSources parent) :
    ∃ index : Fin localWork.val.1.length, side.val.source = (entry.liftLeaf index).val := by
  change side ∈ (entry.sideTrace parent).sources at member
  generalize sameTrace : entry.sideTrace parent = trace at member
  cases trace with
  | whole whole sign half =>
      have equal := Membership.mem_singleton.mp member
      have leaves : localWork.val.1 = [face] :=
        (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans whole
      let index : Fin localWork.val.1.length :=
        (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).cast (congrArg List.length leaves).symm
      refine ⟨index, ?_⟩
      exact congrArg (fun selected : IndexedSide work.leaves => selected.val.source) equal
  | crossing apex branch =>
      rcases Map.mem_map.mp member with ⟨indices, _, equal⟩
      let cached := cutCrossingCache cut apex branch
      have leaves : localWork.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
        (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
          (cutFace_crossing_leaves cut apex branch)
      let index : Fin localWork.val.1.length :=
        (crossingChildOutputIndex indices.1).cast (congrArg List.length leaves).symm
      refine ⟨index, ?_⟩
      exact (congrArg (fun selected : IndexedSide work.leaves => selected.val.source) equal).symm

/-- A shared inherited output side comes from the same original input-face occurrence. -/
theorem LineCuts.Entry.sideSources_sameEntry {first last : Canonical}
    {firstFace lastFace : CoordinateTriangle} {firstCut : AffineCut.Cut first last firstFace}
    {lastCut : AffineCut.Cut first last lastFace}
    {firstWork : {value : Σ leaves, Refinement firstFace leaves // value = cutFace firstCut}}
    {lastWork : {value : Σ leaves, Refinement lastFace leaves // value = cutFace lastCut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (firstEntry : LineCuts.Entry firstFace firstCut firstWork work)
    (lastEntry : LineCuts.Entry lastFace lastCut lastWork work)
    (firstSide lastSide : Fin 3) (side : IndexedSide work.leaves)
    (firstMember : side ∈ firstEntry.sideSources firstSide)
    (lastMember : side ∈ lastEntry.sideSources lastSide) : firstEntry.index = lastEntry.index := by
  obtain ⟨firstIndex, firstEqual⟩ := firstEntry.sideSources_liftedFace firstSide side firstMember
  obtain ⟨lastIndex, lastEqual⟩ := lastEntry.sideSources_liftedFace lastSide side lastMember
  exact firstEntry.liftLeaf_sameEntry lastEntry firstIndex lastIndex (firstEqual.symm.trans lastEqual)

/-- Each output side of a whole-leaf cut retains its exact original parent-side index.

The side is identified by its bounded face occurrence and cyclic corner slots;
no equality of triangle or vertex coordinates is used.
-/
theorem LineCuts.Entry.wholeOutputSide_origin {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (whole : (cutFace cut).1 = [face])
    (side : IndexedSide work.leaves)
    (sameFace : side.val.source = (entry.wholeSideSource whole 0).source) :
    side ∈ entry.sideSources side.val.first := by
  let output : IndexedSide work.leaves := ⟨entry.wholeSideSource whole side.val.first, rfl⟩
  have sameSource : side.val.source = output.val.source := sameFace
  have sameValue : side.val = output.val := indexedSide_eq_of_indices side output sameSource rfl
  have sameSide : side = output := Subtype.ext sameValue
  change side ∈ (entry.sideTrace side.val.first).sources
  generalize same : entry.sideTrace side.val.first = trace
  cases trace with
  | whole selected sign half =>
      cases Subsingleton.elim selected whole
      rw [sameSide]
      exact List.Mem.head _
  | crossing apex branch =>
      have different : (1 : Nat) ≠ 3 := by decide +kernel
      have leaves := whole.symm.trans (cutFace_crossing_leaves cut apex branch)
      exact (different (congrArg List.length leaves)).elim

/-- Any lifted leaf of a whole cut is the single retained whole output face. -/
theorem LineCuts.Entry.wholeLeaf_faceIndex {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (whole : (cutFace cut).1 = [face])
    (index : Fin localWork.val.1.length) :
    (entry.liftLeaf index).val = (entry.wholeSideSource whole 0).source := by
  have same : localWork.val.1 = [face] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans whole
  let only : Fin localWork.val.1.length :=
    (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).cast (congrArg List.length same).symm
  have zero : index.cast (congrArg List.length same) = (0 : Fin 1) :=
    Fin.cases rfl (fun impossible => Fin.elim0 impossible) (index.cast (congrArg List.length same))
  have sameIndex : index = only := by
    apply Fin.ext
    change index.val = 0
    exact congrArg (fun value : Fin 1 => value.val) zero
  exact congrArg (fun slot => (entry.liftLeaf slot).val) sameIndex

/-- A lifted crossing leaf and side recover their exact cached child-side occurrence. -/
theorem LineCuts.Entry.crossingOutputSide_of_lift {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (index : Fin localWork.val.1.length)
    (side : IndexedSide work.leaves) (sameFace : side.val.source = (entry.liftLeaf index).val) :
    let cached := cutCrossingCache cut apex branch
    let same : localWork.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
      (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
        (cutFace_crossing_leaves cut apex branch)
    let child := crossingOutputChildIndex (index.cast (congrArg List.length same))
    side = entry.crossingOutputSide apex branch child side.val.first := by
  let cached := cutCrossingCache cut apex branch
  have same : localWork.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
      (cutFace_crossing_leaves cut apex branch)
  let child := crossingOutputChildIndex (index.cast (congrArg List.length same))
  have localSame : (crossingChildOutputIndex child).cast (congrArg List.length same).symm = index := by
    apply Fin.ext
    change (crossingChildOutputIndex (crossingOutputChildIndex
      (index.cast (congrArg List.length same)))).val = index.val
    rw [crossingChildOutputIndex_output]
    rfl
  have position : (entry.crossingChildPosition apex branch child).val = (entry.liftLeaf index).val :=
    congrArg (fun slot => (entry.liftLeaf slot).val) localSame
  let output := entry.crossingOutputSide apex branch child side.val.first
  have source : side.val.source = output.val.source := sameFace.trans position.symm
  exact Subtype.ext (indexedSide_eq_of_indices side output source rfl)

/-- Different parent-side indices remain distinct in a whole-leaf cut. -/
theorem LineCuts.Entry.wholeSideSource_injective {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (whole : (cutFace cut).1 = [face]) :
    Function.Injective (entry.wholeSideSource whole) := by
  intro firstSide lastSide same
  exact congrArg SewnPrimitiveContacts.SourceEdge.first same

set_option genInjectivity false in
/-- The exact selected cut entry and branch trace for one original indexed side. -/
structure LineCuts.SideStep {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (side : IndexedSide faces) where
  /-- The actual indexed selection from the original traversal. -/
  selected : {value : work.Selection side.val.source // value = work.select side.val.source}
  /-- The exact side trace computed from that selected entry. -/
  trace : {value : selected.val.entry.SideTrace side.val.first //
    value = selected.val.entry.sideTrace side.val.first}

constructive_injectivity LineCuts.SideStep

/-- Select and retain the original cut and branch work for an indexed source side. -/
@[expose] def LineCuts.sideStep {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (side : IndexedSide faces) : work.SideStep side :=
  let selected := work.select side.val.source
  let trace := selected.entry.sideTrace side.val.first
  ⟨⟨selected, rfl⟩, ⟨trace, rfl⟩⟩

/-- Read the indexed children of the same retained selected side work. -/
@[expose] def LineCuts.SideStep.sources {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {side : IndexedSide faces} (step : work.SideStep side) :
    List (IndexedSide work.leaves) := step.trace.val.sources

/-- The retained selected entry has the original source's exact face index. -/
theorem LineCuts.SideStep.selected_index {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {side : IndexedSide faces} (step : work.SideStep side) :
    step.selected.val.entry.index = side.val.source.val := step.selected.val.index_eq

/-- The retained selected face is the face at the original source index. -/
theorem LineCuts.SideStep.selected_face {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {side : IndexedSide faces} (step : work.SideStep side) :
    step.selected.val.face = faces[side.val.source.val]'side.val.source.isLt :=
  (congrArg (fun selection : work.Selection side.val.source => selection.face) step.selected.property).trans
    (work.select_face side.val.source)

/-- Transport one certified indexed side through its selected original traversal entry. -/
@[expose] def LineCuts.sideDescendants {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (side : IndexedSide faces) : List (IndexedSide work.leaves) :=
  (work.sideStep side).sources

/-- The original indexed face side belonging to this retained entry. -/
@[expose] def LineCuts.Entry.parentSide {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) : IndexedSide faces :=
  ⟨⟨⟨entry.index, entry.index_lt⟩, side, (crossingChildSource 0 side).last⟩, rfl⟩

/-- The actual side traversal of an entry's parent side reads that entry's retained trace. -/
theorem LineCuts.Entry.parentSide_descendants {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) :
    work.sideDescendants (entry.parentSide side) = entry.sideSources side := by
  unfold LineCuts.sideDescendants LineCuts.sideStep LineCuts.SideStep.sources
  change ((work.select ⟨entry.index, entry.index_lt⟩).entry.sideTrace side).sources = _
  rw [entry.select_index]
  rfl

/-- An indexed side at an entry's original face index uses that entry's side trace. -/
theorem LineCuts.Entry.sideDescendants_indexedSide {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : IndexedSide faces)
    (same : entry.index = side.val.source.val) :
    work.sideDescendants side = entry.sideSources side.val.first := by
  have parent : entry.parentSide side.val.first = side := by
    apply Subtype.ext
    exact indexedSide_eq_of_indices _ _ (Fin.ext same) rfl
  exact (congrArg work.sideDescendants parent.symm).trans (entry.parentSide_descendants side.val.first)

set_option genInjectivity false in
/-- Ordered cached side work for every original indexed side in one cut traversal. -/
inductive LineCuts.SideBatch {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : List (IndexedSide faces) → Type where
  /-- An empty side list has no selected entries. -/
  | nil : SideBatch work []
  /-- Retain this side's exact selected work and the remaining ordered batch. -/
  | cons (side : IndexedSide faces) {rest : List (IndexedSide faces)}
      (step : {value : work.SideStep side // value = work.sideStep side})
      (remaining : SideBatch work rest) : SideBatch work (side :: rest)

constructive_injectivity LineCuts.SideBatch

/-- Select each supplied side once from the actual retained cut traversal. -/
@[expose] def LineCuts.sideBatch {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) : (sides : List (IndexedSide faces)) → work.SideBatch sides
  | [] => .nil
  | side :: rest =>
      let step := work.sideStep side
      .cons side ⟨step, rfl⟩ (work.sideBatch rest)

/-- Read ordered child sides from the exact retained batch work. -/
@[expose] def LineCuts.SideBatch.sources {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {sides : List (IndexedSide faces)} :
    work.SideBatch sides → List (IndexedSide work.leaves)
  | .nil => []
  | .cons _ step remaining => step.val.sources ++ remaining.sources

/-- Batch readback agrees with following each supplied side in its original order. -/
theorem LineCuts.SideBatch.sources_eq {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {sides : List (IndexedSide faces)} (batch : work.SideBatch sides) :
    batch.sources = sides.flatMap work.sideDescendants := by
  induction batch with
  | nil => rfl
  | cons side step remaining ih =>
      change step.val.sources ++ remaining.sources = (work.sideStep side).sources ++ _
      rw [step.property, ih]
      rfl

/-- Both original source occurrences of one fresh cached crossing seam in the complete output. -/
@[expose] def LineCuts.Entry.crossingOutputSeam {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (seam : Fin 2) :
    SewnPrimitiveContacts.SourceEdge work.leaves.length × SewnPrimitiveContacts.SourceEdge work.leaves.length :=
  let sources := TriangleCut.seamSources seam
  (entry.crossingOutputSource apex branch sources.1.source sources.1.first,
    entry.crossingOutputSource apex branch sources.2.source sources.2.first)

/-- Every actual crossing-child side comes from an original side or a fresh seam occurrence.

The inherited alternative names an unrotated parent side and its actual
`sideSources` list. The fresh alternative names one of the original two seam
occurrences. Classification uses the retained child and side indices, not
coordinate equality; endpoint and repeated-coordinate cases are included.
-/
theorem LineCuts.Entry.crossingOutputSide_origin {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (child side : Fin 3) :
    (∃ parent : Fin 3, entry.crossingOutputSide apex branch child side ∈ entry.sideSources parent) ∨
      ∃ seam : Fin 2, entry.crossingOutputSource apex branch child side =
          (entry.crossingOutputSeam apex branch seam).1 ∨
        entry.crossingOutputSource apex branch child side = (entry.crossingOutputSeam apex branch seam).2 := by
  have inherited (outputChild outputSide rotated : Fin 3)
      (member : entry.crossingOutputSide apex branch outputChild outputSide ∈
        entry.crossingSideIndexed apex branch rotated) :
      ∃ parent : Fin 3, entry.crossingOutputSide apex branch outputChild outputSide ∈ entry.sideSources parent := by
    refine ⟨AffineCut.cornerIndex apex.1 rotated, ?_⟩
    rw [entry.sideSources_crossing apex branch, rotatedSideIndex_cornerIndex]
    exact member
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) child
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side
    · exact Or.inl (inherited 0 0 0 (List.Mem.head _))
    · exact Or.inr ⟨0, Or.inl rfl⟩
    · exact Or.inl (inherited 0 2 2 (List.Mem.tail _ (List.Mem.head _)))
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side
    · exact Or.inl (inherited 1 0 0 (List.Mem.tail _ (List.Mem.head _)))
    · exact Or.inl (inherited 1 1 1 (List.Mem.head _))
    · exact Or.inr ⟨1, Or.inl rfl⟩
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side
    · exact Or.inr ⟨1, Or.inr rfl⟩
    · exact Or.inl (inherited 2 1 2 (List.Mem.head _))
    · exact Or.inr ⟨0, Or.inr rfl⟩

/-- An item different from both displayed entries is not in their ordered list. -/
private theorem not_mem_two {α : Type} {item first last : α} (firstNe : item ≠ first) (lastNe : item ≠ last) :
    item ∉ [first, last] := by
  intro member
  cases Membership.mem_cons.mp member with
  | inl same => exact firstNe same
  | inr rest => exact lastNe (Membership.mem_singleton.mp rest)

/-- The indexed child/side pair for one directed fresh crossing seam occurrence. -/
@[expose] def crossingFreshIndex (seam : Fin 2) (reverse : Bool) : Fin 3 × Fin 3 :=
  let selected := TriangleCut.seamSources seam
  let source := if reverse then selected.2 else selected.1
  (source.source, source.first)

/-- No fresh seam child/side index occurs in a rotated original side trace. -/
private theorem crossingFreshIndex_not_inherited (parent : Fin 3) (seam : Fin 2) (reverse : Bool) :
    crossingFreshIndex seam reverse ∉ crossingSideChildren parent := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) parent <;>
    refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) seam <;>
    cases reverse <;>
    first
    | exact not_mem_two (by decide +kernel) (by decide +kernel)
    | intro member; exact (by decide +kernel : crossingFreshIndex _ _ ≠ (1, 1))
        (Membership.mem_singleton.mp member)

/-- An inherited crossing side is disjoint from every fresh seam side occurrence.

The proof compares original lifted child and corner indices through the
injective cached source map. It does not compare the coordinates of the sides.
-/
theorem LineCuts.Entry.sideSources_disjointCrossingSeam {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (parent : Fin 3) (side : IndexedSide work.leaves)
    (member : side ∈ entry.sideSources parent) (seam : Fin 2) :
    side.val ≠ (entry.crossingOutputSeam apex branch seam).1 ∧
      side.val ≠ (entry.crossingOutputSeam apex branch seam).2 := by
  rw [entry.sideSources_crossing apex branch parent] at member
  rcases Map.mem_map.mp member with ⟨indices, originalMember, same⟩
  have distinct (reverse : Bool) : side.val ≠
      (if reverse then (entry.crossingOutputSeam apex branch seam).2
       else (entry.crossingOutputSeam apex branch seam).1) := by
    intro equal
    have sourceEqual := (congrArg Subtype.val same).trans equal
    have rawEqual : entry.crossingOutputSource apex branch indices.1 indices.2 =
        entry.crossingOutputSource apex branch (crossingFreshIndex seam reverse).1
          (crossingFreshIndex seam reverse).2 := by
      cases reverse <;> exact sourceEqual
    have sameIndices : indices = crossingFreshIndex seam reverse :=
      entry.crossingOutputSource_injective apex branch rawEqual
    have prohibited : crossingFreshIndex seam reverse ∈ crossingSideChildren (rotatedSideIndex apex.1 parent) :=
      Eq.mp (congrArg (fun value => value ∈ crossingSideChildren (rotatedSideIndex apex.1 parent)) sameIndices)
        originalMember
    exact crossingFreshIndex_not_inherited (rotatedSideIndex apex.1 parent) seam reverse prohibited
  exact ⟨distinct false, distinct true⟩

/-- The rotated original parent side of each inherited crossing-child index. -/
private def crossingInheritedParent (indices : Fin 3 × Fin 3) : Option (Fin 3) :=
  Fin.cases (Fin.cases (some 0) (Fin.cases none (Fin.cases (some 2) Fin.elim0)) indices.2)
    (Fin.cases (Fin.cases (some 0) (Fin.cases (some 1) (Fin.cases none Fin.elim0)) indices.2)
      (Fin.cases (Fin.cases none (Fin.cases (some 2) (Fin.cases none Fin.elim0)) indices.2)
        Fin.elim0)) indices.1

/-- Each retained inherited child index decodes to its original rotated side. -/
private theorem crossingInheritedParent_of_mem (parent : Fin 3) (indices : Fin 3 × Fin 3)
    (member : indices ∈ crossingSideChildren parent) : crossingInheritedParent indices = some parent := by
  revert member
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) parent
  · intro member
    change indices ∈ [(0, 0), (1, 0)] at member
    cases Membership.mem_cons.mp member with
    | inl same => cases same; rfl
    | inr tail =>
        have same := Membership.mem_singleton.mp tail
        cases same
        rfl
  · intro member
    change indices ∈ [(1, 1)] at member
    have same := Membership.mem_singleton.mp member
    cases same
    rfl
  · intro member
    change indices ∈ [(2, 1), (0, 2)] at member
    cases Membership.mem_cons.mp member with
    | inl same => cases same; rfl
    | inr tail =>
        have same := Membership.mem_singleton.mp tail
        cases same
        rfl

/-- An actual inherited crossing-side occurrence has a unique original parent side index. -/
theorem LineCuts.Entry.crossingSide_uniqueParent {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (side : IndexedSide work.leaves)
    (firstParent lastParent : Fin 3) (firstMember : side ∈ entry.sideSources firstParent)
    (lastMember : side ∈ entry.sideSources lastParent) : firstParent = lastParent := by
  rw [entry.sideSources_crossing apex branch firstParent] at firstMember
  rw [entry.sideSources_crossing apex branch lastParent] at lastMember
  rcases Map.mem_map.mp firstMember with ⟨firstIndices, firstIn, firstSame⟩
  rcases Map.mem_map.mp lastMember with ⟨lastIndices, lastIn, lastSame⟩
  have sourceEqual : entry.crossingOutputSource apex branch firstIndices.1 firstIndices.2 =
      entry.crossingOutputSource apex branch lastIndices.1 lastIndices.2 :=
    congrArg Subtype.val (firstSame.trans lastSame.symm)
  have equalIndices : firstIndices = lastIndices := entry.crossingOutputSource_injective apex branch sourceEqual
  have firstRead := crossingInheritedParent_of_mem (rotatedSideIndex apex.1 firstParent) firstIndices firstIn
  have lastRead := crossingInheritedParent_of_mem (rotatedSideIndex apex.1 lastParent) lastIndices lastIn
  have rotatedEqual : rotatedSideIndex apex.1 firstParent = rotatedSideIndex apex.1 lastParent := by
    apply Option.some.inj
    exact firstRead.symm.trans ((congrArg crossingInheritedParent equalIndices).trans lastRead)
  exact (rotatedSideIndex_original apex.1 firstParent).symm.trans
    ((congrArg (AffineCut.cornerIndex apex.1) rotatedEqual).trans (rotatedSideIndex_original apex.1 lastParent))

/-- An inherited output side has a unique original side slot within its retained entry. -/
theorem LineCuts.Entry.sideSources_uniqueParent {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : IndexedSide work.leaves)
    (firstParent lastParent : Fin 3) (firstMember : side ∈ entry.sideSources firstParent)
    (lastMember : side ∈ entry.sideSources lastParent) : firstParent = lastParent := by
  generalize selected : entry.sideBranch = trace
  cases trace with
  | whole whole sign half =>
      have firstRead : side.val.first = firstParent := by
        change side ∈ (entry.sideBranch.retarget entry firstParent).sources at firstMember
        rw [selected] at firstMember
        exact congrArg (fun item : IndexedSide work.leaves => item.val.first)
          (Membership.mem_singleton.mp firstMember)
      have lastRead : side.val.first = lastParent := by
        change side ∈ (entry.sideBranch.retarget entry lastParent).sources at lastMember
        rw [selected] at lastMember
        exact congrArg (fun item : IndexedSide work.leaves => item.val.first)
          (Membership.mem_singleton.mp lastMember)
      exact firstRead.symm.trans lastRead
  | crossing apex branch =>
      exact entry.crossingSide_uniqueParent apex branch side firstParent lastParent firstMember lastMember

/-- The finite crossing-side table never repeats a child and side index. -/
private theorem crossingSideChildren_nodup (side : Fin 3) : (crossingSideChildren side).Nodup := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> decide +kernel

/-- Every retained side trace has distinct indexed output occurrences.

Crossing traces use the original finite child/side table and its injective
lift. Whole traces have one occurrence. Endpoint ties do not identify the
two child indices.
-/
theorem LineCuts.Entry.sideSources_nodup {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (side : Fin 3) : (entry.sideSources side).Nodup := by
  generalize selected : entry.sideBranch = trace
  cases trace with
  | whole whole sign half =>
      change (entry.sideBranch.retarget entry side).sources.Nodup
      rw [selected]
      exact Nodup.nodup_singleton _
  | crossing apex branch =>
      rw [entry.sideSources_crossing apex branch side]
      unfold LineCuts.Entry.crossingSideIndexed
      apply Nodup.nodup_map_of_injective ?_ (crossingSideChildren_nodup _)
      intro firstIndices lastIndices same
      exact entry.crossingOutputSource_injective apex branch (congrArg Subtype.val same)

/-- An actual inherited output side has a unique original indexed parent side.

The proof compares retained input face positions and cyclic side slots; it
does not identify distinct face occurrences or corners by coordinate values.
-/
theorem LineCuts.sideDescendants_uniqueParent {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (firstParent lastParent : IndexedSide faces)
    (side : IndexedSide work.leaves) (firstMember : side ∈ work.sideDescendants firstParent)
    (lastMember : side ∈ work.sideDescendants lastParent) : firstParent = lastParent := by
  let firstSelected := work.select firstParent.val.source
  let lastSelected := work.select lastParent.val.source
  let firstEntry := firstSelected.entry
  let lastEntry := lastSelected.entry
  have firstTrace : side ∈ firstEntry.sideSources firstParent.val.first := firstMember
  have lastTrace : side ∈ lastEntry.sideSources lastParent.val.first := lastMember
  have sameEntry := firstEntry.sideSources_sameEntry lastEntry firstParent.val.first lastParent.val.first
    side firstTrace lastTrace
  have face : firstParent.val.source = lastParent.val.source := Fin.ext
    (firstSelected.index_eq.symm.trans (sameEntry.trans lastSelected.index_eq))
  have sameTrace : firstEntry.sideSources lastParent.val.first = lastEntry.sideSources lastParent.val.first :=
    congrArg (fun index => (work.select index).entry.sideSources lastParent.val.first) face
  have lastOnFirst : side ∈ firstEntry.sideSources lastParent.val.first :=
    Eq.mpr (congrArg (fun sides => side ∈ sides) sameTrace) lastTrace
  have corner := firstEntry.sideSources_uniqueParent side firstParent.val.first lastParent.val.first
    firstTrace lastOnFirst
  exact Subtype.ext (indexedSide_eq_of_indices firstParent lastParent face corner)

/-- The actual one-cut descendants of an indexed side have no repeated occurrences. -/
theorem LineCuts.sideDescendants_nodup {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (side : IndexedSide faces) : (work.sideDescendants side).Nodup :=
  (work.select side.val.source).entry.sideSources_nodup side.val.first

/-- A retained side batch preserves distinct original indexed occurrences. -/
theorem LineCuts.SideBatch.sources_nodup {first last : Canonical} {faces : List CoordinateTriangle}
    {work : LineCuts first last faces} {sides : List (IndexedSide faces)} (batch : work.SideBatch sides)
    (distinct : sides.Nodup) : batch.sources.Nodup := by
  have outputs : (sides.flatMap work.sideDescendants).Nodup :=
    Nodup.flatMap work.sideDescendants distinct (fun side _ => work.sideDescendants_nodup side)
      (fun firstSide _ lastSide _ different output firstMember lastMember =>
        different (work.sideDescendants_uniqueParent firstSide lastSide output firstMember lastMember))
  exact Eq.mpr (congrArg List.Nodup batch.sources_eq) outputs

/-- Decode the fresh seam and direction from an original crossing child/side index. -/
private def crossingFreshChoice (indices : Fin 3 × Fin 3) : Option (Fin 2 × Bool) :=
  Fin.cases (Fin.cases none (Fin.cases (some (0, false)) (Fin.cases none Fin.elim0)) indices.2)
    (Fin.cases (Fin.cases none (Fin.cases none (Fin.cases (some (1, false)) Fin.elim0)) indices.2)
      (Fin.cases (Fin.cases (some (1, true)) (Fin.cases none (Fin.cases (some (0, true)) Fin.elim0)) indices.2)
        Fin.elim0)) indices.1

/-- Fresh seam child and direction retain their original finite indices. -/
private theorem crossingFreshChoice_index (seam : Fin 2) (reverse : Bool) :
    crossingFreshChoice (crossingFreshIndex seam reverse) = some (seam, reverse) := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) seam <;> cases reverse <;> rfl

/-- Different fresh seam selections cannot denote the same lifted source occurrence. -/
theorem LineCuts.Entry.crossingOutputSeam_unique {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (firstSeam lastSeam : Fin 2)
    (firstReverse lastReverse : Bool)
    (same : (if firstReverse then (entry.crossingOutputSeam apex branch firstSeam).2
      else (entry.crossingOutputSeam apex branch firstSeam).1) =
      (if lastReverse then (entry.crossingOutputSeam apex branch lastSeam).2
      else (entry.crossingOutputSeam apex branch lastSeam).1)) :
    firstSeam = lastSeam ∧ firstReverse = lastReverse := by
  have sameSource : entry.crossingOutputSource apex branch (crossingFreshIndex firstSeam firstReverse).1
        (crossingFreshIndex firstSeam firstReverse).2 =
      entry.crossingOutputSource apex branch (crossingFreshIndex lastSeam lastReverse).1
        (crossingFreshIndex lastSeam lastReverse).2 := by
    cases firstReverse <;> cases lastReverse <;> exact same
  have sameIndices := entry.crossingOutputSource_injective apex branch sameSource
  have sameChoice : some (firstSeam, firstReverse) = some (lastSeam, lastReverse) :=
    (crossingFreshChoice_index firstSeam firstReverse).symm.trans
      ((congrArg crossingFreshChoice sameIndices).trans (crossingFreshChoice_index lastSeam lastReverse))
  have samePair := Option.some.inj sameChoice
  exact ⟨congrArg Prod.fst samePair, congrArg Prod.snd samePair⟩

/-- The two retained output occurrences of either fresh seam have opposite coordinates. -/
theorem LineCuts.Entry.crossingOutputSeam_opposite {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (seam : Fin 2) :
    sourceCoordinates work.leaves (entry.crossingOutputSeam apex branch seam).2 =
      (sourceCoordinates work.leaves (entry.crossingOutputSeam apex branch seam).1).swap := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) seam
  · change sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 2 2) =
      (sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 0 1)).swap
    rw [entry.crossingOutputSource_read apex branch 2 2, entry.crossingOutputSource_read apex branch 0 1]
    rfl
  · change sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 2 0) =
      (sourceCoordinates work.leaves (entry.crossingOutputSource apex branch 1 2)).swap
    rw [entry.crossingOutputSource_read apex branch 2 0, entry.crossingOutputSource_read apex branch 1 2]
    rfl

/-- The opposite sides of a fresh seam are distinct original child-side occurrences. -/
theorem LineCuts.Entry.crossingOutputSeam_distinct {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (seam : Fin 2) :
    (entry.crossingOutputSeam apex branch seam).1 ≠ (entry.crossingOutputSeam apex branch seam).2 := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)) seam
  · intro same
    change entry.crossingOutputSource apex branch 0 1 = entry.crossingOutputSource apex branch 2 2 at same
    have indices : ((0, 1) : Fin 3 × Fin 3) = (2, 2) := by
      apply entry.crossingOutputSource_injective apex branch
      exact same
    have child : (0 : Fin 3) = 2 := congrArg Prod.fst indices
    exact (by decide +kernel : (0 : Fin 3) ≠ 2) child
  · intro same
    change entry.crossingOutputSource apex branch 1 2 = entry.crossingOutputSource apex branch 2 0 at same
    have indices : ((1, 2) : Fin 3 × Fin 3) = (2, 0) := by
      apply entry.crossingOutputSource_injective apex branch
      exact same
    have child : (1 : Fin 3) = 2 := congrArg Prod.fst indices
    exact (by decide +kernel : (1 : Fin 3) ≠ 2) child

/-- Two distinct indexed face sides whose coordinate readings are opposite. -/
abbrev IndexedSeam (faces : List CoordinateTriangle) :=
  {pair : SewnPrimitiveContacts.SourceEdge faces.length × SewnPrimitiveContacts.SourceEdge faces.length //
    sourceCoordinates faces pair.2 = (sourceCoordinates faces pair.1).swap ∧ pair.1 ≠ pair.2}

/-- Retain both indexed output occurrences and their laws for one actual crossing seam. -/
@[expose] def LineCuts.Entry.indexedCrossingSeam {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) (seam : Fin 2) : IndexedSeam work.leaves :=
  ⟨entry.crossingOutputSeam apex branch seam,
    entry.crossingOutputSeam_opposite apex branch seam, entry.crossingOutputSeam_distinct apex branch seam⟩

/-- Read the indexed incidence certificate from the actual crossing selected by a retained cut entry. -/
theorem LineCuts.Entry.crossingIncidence {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (_entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    EdgeReordering ([TriangleCut.faces 0, TriangleCut.faces 1, TriangleCut.faces 2].flatMap
      OrientedTriangle.boundary) (TriangleCut.boundary ++ pairedEdgeOccurrences [⟨1, 4⟩, ⟨3, 1⟩]) :=
  crossingPatch_incidence (cutCrossingCache cut apex branch)

/-- The two directed child occurrences on the first original side of a cached crossing.

Both locations refer to the literal ordered children used by `cutFace`.
The cached point is retained even when it coincides with the old endpoint.
-/
@[expose] def crossingFirstEdges {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex) :
    EdgeLocation cached.original.first (cached.point 0)
      [cached.children.2.2, cached.children.1, cached.children.2.1] ×
    EdgeLocation (cached.point 0) cached.original.second
      [cached.children.2.2, cached.children.1, cached.children.2.1] := by
  constructor
  · refine ⟨[cached.children.2.2], cached.children.1, [cached.children.2.1], rfl, cached.point 1, ?_⟩
    left
    rw [cached.point_zero, cached.point_one, cached.children_eq, AffineCut.childFactory_first]
  · refine ⟨[cached.children.2.2, cached.children.1], cached.children.2.1, [], rfl,
      cached.original.third, ?_⟩
    left
    rw [cached.point_zero, cached.children_eq, AffineCut.childFactory_second]

/-- The two directed child occurrences on the third-to-first side of a cached crossing.

The original cyclic edge runs from the cached third vertex to the apex;
the returned locations use the same stored second crossing coordinate.
-/
@[expose] def crossingLastEdges {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex) :
    EdgeLocation cached.original.third (cached.point 1)
      [cached.children.2.2, cached.children.1, cached.children.2.1] ×
    EdgeLocation (cached.point 1) cached.original.first
      [cached.children.2.2, cached.children.1, cached.children.2.1] := by
  constructor
  · refine ⟨[], cached.children.2.2, [cached.children.1, cached.children.2.1], rfl, cached.point 0, ?_⟩
    right; right
    rw [cached.point_zero, cached.point_one, cached.children_eq, AffineCut.childFactory_third]
  · refine ⟨[cached.children.2.2], cached.children.1, [cached.children.2.1], rfl, cached.point 0, ?_⟩
    right; left
    rw [cached.point_zero, cached.point_one, cached.children_eq, AffineCut.childFactory_first]

/-- The original second-to-third edge remains whole in the cached crossing children.

This side joins the two weakly opposite vertices; it is retained by the
third ordered child even when its endpoints or crossing points coincide.
-/
@[expose] def crossingBaseEdge {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cached : AffineCut.CrossingCache first last triangle apex) :
    EdgeLocation cached.original.second cached.original.third
      [cached.children.2.2, cached.children.1, cached.children.2.1] := by
  refine ⟨[cached.children.2.2, cached.children.1], cached.children.2.1, [], rfl, cached.point 0, ?_⟩
  right; right
  rw [cached.point_zero, cached.children_eq, AffineCut.childFactory_second]

/-- Locate an original directed edge in an actual uncut local occurrence.

The whole-leaf equality is supplied by the actual on-line or one-sided
classification, and the selected edge retains the original cyclic face.
-/
@[expose] def cutWholeEdge {first last a b opposite : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    (whole : (cutFace cut).1 = [face]) (cycle : CyclicFace face a b opposite) :
    EdgeLocation a b localWork.val.1 := by
  have same : localWork.val.1 = [face] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans whole
  exact Eq.mpr (congrArg (EdgeLocation a b) same) ⟨[], face, [], rfl, opposite, cycle⟩

/-- Lift an original edge of an actual uncut entry into the complete traversal output. -/
@[expose] def LineCuts.Entry.wholeEdge {first last a b opposite : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work)
    (whole : (cutFace cut).1 = [face]) (cycle : CyclicFace face a b opposite) :
    EdgeLocation a b work.leaves :=
  entry.liftEdge (cutWholeEdge (localWork := localWork) whole cycle)

/-- A whole-leaf coordinate edge and the indexed side lift retain the same output face occurrence.

The side index remains on `wholeSideSource`, independently of coordinate
coincidences in the cyclic presentation used by the existing edge trace.
-/
theorem LineCuts.Entry.wholeSideSource_faceIndex {first last a b opposite : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (whole : (cutFace cut).1 = [face])
    (side : Fin 3) (cycle : CyclicFace face a b opposite) :
    (entry.wholeSideSource whole side).source = (entry.wholeEdge whole cycle).faceIndex := by
  have same : localWork.val.1 = [face] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans whole
  let localIndex : Fin localWork.val.1.length :=
    (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).cast (congrArg List.length same).symm
  have localSame : (cutWholeEdge (localWork := localWork) whole cycle).faceIndex = localIndex := by
    apply Fin.ext
    exact EdgeLocation.reindex_facePosition same ⟨[], face, [], rfl, opposite, cycle⟩
  change (entry.liftLeaf localIndex).val = (entry.liftEdge (cutWholeEdge whole cycle)).faceIndex
  exact (congrArg (fun index => (entry.liftLeaf index).val) localSame).symm.trans
    (entry.liftEdge_faceIndex (cutWholeEdge whole cycle)).symm

/-- The whole-cut indexed side and existing coordinate edge trace select the same occurrence and endpoints. -/
theorem LineCuts.Entry.wholeSideSource_matchesEdge {first last : Canonical}
    {face : CoordinateTriangle} {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (whole : (cutFace cut).1 = [face]) (side : Fin 3) :
    (entry.wholeSideSource whole side).source =
        (entry.wholeEdge whole (CyclicFace.coordinateSide face side)).faceIndex ∧
      sourceCoordinates work.leaves (entry.wholeSideSource whole side) = coordinateSide face side :=
  ⟨entry.wholeSideSource_faceIndex whole side (CyclicFace.coordinateSide face side),
    entry.wholeSideSource_coordinates whole side⟩

/-- Read all three original-side edges from the same cached local crossing work.

The two split sides and unchanged opposite side are located in the exact
local leaves retained by the supplied cut, including endpoint degeneracies.
-/
@[expose] def cutCrossingEdges {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    let cached := cutCrossingCache cut apex branch
    (EdgeLocation cached.original.first (cached.point 0) localWork.val.1 ×
      EdgeLocation (cached.point 0) cached.original.second localWork.val.1) ×
    (EdgeLocation cached.original.third (cached.point 1) localWork.val.1 ×
      EdgeLocation (cached.point 1) cached.original.first localWork.val.1) ×
    EdgeLocation cached.original.second cached.original.third localWork.val.1 := by
  let cached := cutCrossingCache cut apex branch
  have same : localWork.val.1 = [cached.children.2.2, cached.children.1, cached.children.2.1] :=
    (congrArg (fun value : Σ leaves, Refinement face leaves => value.1) localWork.property).trans
      (cutFace_crossing_leaves cut apex branch)
  let retain := fun {a b : Canonical}
      (edge : EdgeLocation a b [cached.children.2.2, cached.children.1, cached.children.2.1]) =>
    Eq.mpr (congrArg (EdgeLocation a b) same) edge
  let firstEdges := crossingFirstEdges cached
  let lastEdges := crossingLastEdges cached
  let baseEdge := crossingBaseEdge cached
  exact ⟨⟨retain firstEdges.1, retain firstEdges.2⟩,
    ⟨retain lastEdges.1, retain lastEdges.2⟩, retain baseEdge⟩

/-- Lift all original-side edge readings from a selected cached crossing.

The exact local readings are taken from the selected entry's stored cut and
then located in the complete ordered traversal output.
-/
@[expose] def LineCuts.Entry.crossingEdges {first last : Canonical} {face : CoordinateTriangle}
    {cut : AffineCut.Cut first last face}
    {localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut}}
    {faces : List CoordinateTriangle} {work : LineCuts first last faces}
    (entry : LineCuts.Entry face cut localWork work) (apex : AffineCut.Apex first last cut.original)
    (branch : cut.classification = .inr (.inr apex)) :
    let cached := cutCrossingCache cut apex branch
    (EdgeLocation cached.original.first (cached.point 0) work.leaves ×
      EdgeLocation (cached.point 0) cached.original.second work.leaves) ×
    (EdgeLocation cached.original.third (cached.point 1) work.leaves ×
      EdgeLocation (cached.point 1) cached.original.first work.leaves) ×
    EdgeLocation cached.original.second cached.original.third work.leaves := by
  let edges := cutCrossingEdges (localWork := localWork) apex branch
  exact ⟨⟨entry.liftEdge edges.1.1, entry.liftEdge edges.1.2⟩,
    ⟨entry.liftEdge edges.2.1.1, entry.liftEdge edges.2.1.2⟩, entry.liftEdge edges.2.2⟩

end Purelib.Geometry.Triangles.BoxRefinement
