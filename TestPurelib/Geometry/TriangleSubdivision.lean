module

import Purelib.Geometry.Triangles.Metric.EdgeSplit
import Purelib.Geometry.Triangles.Metric.Insertion
import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Geometry.Surfaces.Triangulation.Face.Sector
import Purelib.Geometry.Triangles.InteriorPoint
import Purelib.Geometry.Plane.Point.Segment
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Surfaces.Triangulation.Face.Insertion
import Purelib.Geometry.Surfaces.Triangulation.Face.EdgeSplit
import Purelib.Topology.Surface.Triangulation.Insertion.Gluing
import TestPurelib.Topology.Surface.Annulus
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-!
# Rational metric triangle subdivision regressions

An obtuse original corner in a nonorthogonal parameter-five chart is split
through retained rational points. The executable constructors and their local
proofs preserve its lift and give the inserted interior and boundary stars.
-/

namespace TestPurelib.Geometry.TriangleSubdivision

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Metric
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Surfaces.Triangulation (Face FaceData)
open Purelib.Topology
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The nonorthogonal positive chart used by both actual subdivision moves. -/
private def metric : Gram Rational := Gram.ofCoefficients 2 1 3

/-- Both principal positivity conditions are checked in the exact retained form. -/
private theorem positive : metric.Positive := by constructor <;> decide

/-- The original first point. -/
private def a : Point Rational := ⟨0, 0⟩

/-- The original second point. -/
private def b : Point Rational := ⟨4, 0⟩

/-- The original third point makes the first metric corner obtuse. -/
private def c : Point Rational := ⟨-2, 2⟩

/-- The original triangle's complete retained corner bank. -/
private def original : Dissection metric a b c := Dissection.ofVertices metric positive a b c (by decide)

/-- The inserted interior point retains its actual normalized barycentric data. -/
private def interior : InteriorPoint a b c :=
  InteriorPoint.ofWeights a b c (1 / 4) (1 / 4) (1 / 2) (by decide) (by decide) (by decide) (by decide)

/-- The actual three child triangle caches adopt that same interior point. -/
private def insertion : Insertion original interior := Insertion.ofInterior positive original interior

/-- The computed retained interior point is the expected exact rational point. -/
example : interior.point = ⟨0, 1⟩ := by decide

/-- The original obtuse corner has its actual negative pairing and positive oriented determinant. -/
example : original.first.turn.re = -8 ∧ original.first.turn.im = 8 := by constructor <;> decide

/-- The first split sector has the actual original metric pairing and orientation. -/
example : insertion.first.first.turn.re = 4 ∧ insertion.first.first.turn.im = 4 := by constructor <;> decide

/-- The old obtuse corner is preserved with its complete lift. -/
example : Lifted.compose (insertion.first.first.lifted positive) (insertion.third.second.lifted positive) =
    original.first.lifted positive := insertion.first_corner positive

/-- The retained new interior sectors give a full turn whose integer winding is one. -/
example : (insertion.interiorSum positive).winding = 1 := by
  rewrite [insertion.interiorSum_eq_fullTurn positive]
  rfl

/-- The inserted interior vertex has zero actual lifted defect. -/
example : Lifted.compose (Lifted.fullTurn positive.2) (insertion.interiorSum positive).inverse =
    Lifted.zero positive.2 := insertion.interiorDefect_eq_zero positive

/-- The retained point for splitting the original first edge. -/
private def segment : Point.SegmentPoint a b := Point.SegmentPoint.ofFraction a b (1 / 3) (by decide) (by decide)

/-- The actual two child triangle caches use the original chart and interpolation point. -/
private def edgeSplit : EdgeSplit original segment := EdgeSplit.ofSegment positive original segment

/-- The retained edge point is the expected exact rational interpolation. -/
example : segment.point = ⟨4 / 3, 0⟩ := by decide

/-- The original first endpoint's actual lifted corner is retained. -/
example : edgeSplit.first.first.lifted positive = original.first.lifted positive := edgeSplit.first_corner positive

/-- The original second endpoint's actual lifted corner is retained. -/
example : edgeSplit.second.second.lifted positive = original.second.lifted positive := edgeSplit.second_corner positive

/-- The actual opposite old corner is split with its complete lift. -/
example : Lifted.compose (edgeSplit.first.third.lifted positive) (edgeSplit.second.third.lifted positive) =
    original.third.lifted positive := edgeSplit.third_corner positive

/-- A new boundary point has an exact lifted half-turn star and zero winding. -/
example : (edgeSplit.edgeSum positive).winding = 0 := by
  rewrite [edgeSplit.edgeSum_eq_halfTurn positive]
  rfl

/-- The inserted boundary point has zero actual lifted boundary turning. -/
example : Lifted.compose (Lifted.halfTurn positive.2) (edgeSplit.edgeSum positive).inverse =
    Lifted.zero positive.2 := edgeSplit.boundaryTurning_eq_zero positive

/-- The same nonorthogonal original chart is retained at one actual original annulus face index. -/
private def faceData : FaceData := ⟨metric, .cons a (.cons b (.cons c .nil))⟩

/-- The original surface face adopts the same complete dissection and materializes its original metric caches. -/
private def originalFace : Face TestPurelib.Topology.Surface.Annulus.owner 0 faceData :=
  Face.ofTriangle positive (by decide) original

/-- The same original cached face and retained interior point construct one shared child-cache insertion. -/
private def faceInsertion : Face.Insertion originalFace interior := Face.Insertion.ofInterior originalFace interior

/-- Each actual target child retains the original selected face and the computed local child caches. -/
private def childFace (position : Fin 3) :
    Face (Surface.Triangulation.Insertion.ofFace TestPurelib.Topology.Surface.Annulus.owner 0)
      (Surface.Triangulation.Insertion.childFace position) (faceData.child interior.point position) :=
  faceInsertion.face (Surface.Triangulation.Insertion.ofFace TestPurelib.Topology.Surface.Annulus.owner 0)
    (Surface.Triangulation.Insertion.childFace position) position
    (Surface.Triangulation.Insertion.faces_child TestPurelib.Topology.Surface.Annulus.owner 0 position)

/-- Every actual child executes its exact original cached outgoing quadrance. -/
example (position : Fin 3) : (childFace position).quadrances 0 = originalFace.quadrances position :=
  faceInsertion.face_original_quadrance _ _ position _

/-- Both actual oriented occurrences of each new radial cell execute the same retained quadrance entry. -/
example (position : Fin 3) : (childFace position).quadrances 1 =
    (childFace (Corner.nextPosition position)).quadrances 2 := by
  change faceInsertion.radialQuadrances position =
    faceInsertion.radialQuadrances (Corner.previousPosition (Corner.nextPosition position))
  rewrite [Corner.previous_next_position]
  rfl

/-- The split original obtuse corner is preserved in the actual target face direction caches. -/
example : Lifted.compose ((childFace 0).cornerTurn 0) ((childFace 2).cornerTurn 1) = originalFace.cornerTurn 0 := by
  rewrite [(childFace 0).cornerTurn_first, (childFace 2).cornerTurn_second, originalFace.cornerTurn_first]
  exact faceInsertion.triangles.first_corner positive

/-- Every original edge position retains its own same-parent interpolation request. -/
private def faceSegment (position : Fin 3) :
    Point.SegmentPoint (faceData.points position) (faceData.points (Corner.nextPosition position)) :=
  Point.SegmentPoint.ofFraction _ _ (1 / 3) (by decide) (by decide)

/-- The actual metric face split retains the arbitrary original corner position and its original face caches. -/
private def faceEdgeSplit (position : Fin 3) : Face.EdgeSplit originalFace position (faceSegment position) :=
  Face.EdgeSplit.ofSegment originalFace position (faceSegment position)

/-- Both cyclic cache views preserve each first original endpoint's actual lifted corner. -/
example (position : Fin 3) : (faceEdgeSplit position).cornerTurn 0 0 = originalFace.cornerTurn position :=
  (faceEdgeSplit position).first_corner

/-- Every second original endpoint keeps its same original cache position and complete lift. -/
example (position : Fin 3) : (faceEdgeSplit position).cornerTurn 1 1 =
    originalFace.cornerTurn (Corner.nextPosition position) := (faceEdgeSplit position).second_corner

/-- Every opposite original corner is preserved through its two actual retained child sectors. -/
example (position : Fin 3) :
    Lifted.compose ((faceEdgeSplit position).cornerTurn 0 2) ((faceEdgeSplit position).cornerTurn 1 2) =
      originalFace.cornerTurn (Corner.previousPosition position) := (faceEdgeSplit position).opposite_corner

/-- Each actual split boundary star gives a half turn, including at original cyclic position two. -/
example (position : Fin 3) :
    Lifted.compose ((faceEdgeSplit position).cornerTurn 0 1) ((faceEdgeSplit position).cornerTurn 1 0) =
      Lifted.halfTurn positive.2 := (faceEdgeSplit position).boundary_sum

/-- The child quadrances directly read the two retained original edges and the same radial entry. -/
private theorem split_quadrances {position : Fin 3}
    (split : Face.EdgeSplit originalFace position (faceSegment position)) :
    split.quadrances 0 2 = originalFace.quadrances (Corner.previousPosition position) ∧
      split.quadrances 1 1 = originalFace.quadrances (Corner.nextPosition position) ∧
      split.quadrances 0 1 = split.quadrances 1 2 :=
  ⟨rfl, rfl, rfl⟩

/-- The actual children execute the two retained original edge caches and share the radial quadrance. -/
example (position : Fin 3) :
    (faceEdgeSplit position).quadrances 0 2 = originalFace.quadrances (Corner.previousPosition position) ∧
      (faceEdgeSplit position).quadrances 1 1 = originalFace.quadrances (Corner.nextPosition position) ∧
      (faceEdgeSplit position).quadrances 0 1 = (faceEdgeSplit position).quadrances 1 2 :=
  split_quadrances (faceEdgeSplit position)

/-- Both actual boundary portions derive their quadrances from the same retained original edge cache. -/
example (position : Fin 3) (half : Fin 2) : (faceEdgeSplit position).halfQuadrances half =
    (if half.val = 0 then (1 / 3 : Rational) else 1 - 1 / 3) ^ 2 * originalFace.quadrances position :=
  (faceEdgeSplit position).half_eq half

/-- Reversing a split-edge request consumes its same original cached interpolation point. -/
example (position : Fin 3) : (faceSegment position).reverse.point = (faceSegment position).point := rfl

/-- The reversed request retains the complementary fraction in the actual opposite endpoint order. -/
example (position : Fin 3) : (faceSegment position).reverse.fraction = (1 - 1 / 3 : Rational) := rfl

/-- Each first endpoint consumes the exact retained original normalized direction cache. -/
example (position : Fin 3) : (faceEdgeSplit position).directions 0 0 = originalFace.directions position := by
  unfold Face.EdgeSplit.directions
  rewrite [vectorOfFn_apply]
  rfl

/-- Each second endpoint consumes its same original direction cache at the retained next position. -/
example (position : Fin 3) : (faceEdgeSplit position).directions 1 1 =
    originalFace.directions (Corner.nextPosition position) := by
  unfold Face.EdgeSplit.directions
  rewrite [vectorOfFn_apply]
  rfl

/-- Every cyclic child half-edge scales its same original nonorthogonal cached outgoing axis. -/
example (position : Fin 3) (half : Fin 2) :
    let axis := originalFace.triangle.edgeVectorAt position
    ((faceEdgeSplit position).triangle half).edgeVectorAt 0 =
      ⟨(if half.val = 0 then (1 / 3 : Rational) else 1 - 1 / 3) * axis.x,
        (if half.val = 0 then (1 / 3 : Rational) else 1 - 1 / 3) * axis.y⟩ :=
  (faceEdgeSplit position).triangle_halfVector half

/-- The actual original obtuse sector is exhaustively split at every tested vector, including all seam rays. -/
example (vector : Point Rational) :
    Plane.Sector.Contains original.first.left original.first.right vector ↔
      Plane.Sector.Contains insertion.first.first.left insertion.first.first.right vector ∨
        Plane.Sector.Contains insertion.third.second.left insertion.third.second.right vector :=
  Corner.split_partition original.first insertion.first.first insertion.third.second vector

/-- The six old-vertex sectors retain a geometric certificate of the three actual cuts of the original dissection. -/
private def refined := Dissection.Refinement.ofInsertion insertion

/-- The actual finite geometric refinement evaluates to one half plane in its original nonidentity Gram parameter. -/
example : Lifted.sum positive.2 (Metric.Sector.lifted positive)
    [Metric.Sector.ofCorner insertion.first.first, Metric.Sector.ofCorner insertion.third.second,
      Metric.Sector.ofCorner insertion.second.first, Metric.Sector.ofCorner insertion.first.second,
      Metric.Sector.ofCorner insertion.third.first, Metric.Sector.ofCorner insertion.second.second] =
      Lifted.halfTurn positive.2 := refined.lifted_sum positive

/-- The actual edge split retains its original dissection and its one genuine opposite-corner cut. -/
private def edgeRefined := Dissection.Refinement.ofEdgeSplit edgeSplit

/-- The retained original endpoint sectors and actual two opposite subcorners still give the original half plane. -/
example : Lifted.sum positive.2 (Metric.Sector.lifted positive)
    [Metric.Sector.ofCorner original.first, Metric.Sector.ofCorner original.second,
      Metric.Sector.ofCorner edgeSplit.first.third, Metric.Sector.ofCorner edgeSplit.second.third] =
      Lifted.halfTurn positive.2 := edgeRefined.lifted_sum positive

/-- The inherited endpoint rays use one retained original identity matrix. -/
private def identityMap : Matrix2.Invertible Rational := Matrix2.Invertible.identity (by decide)

/-- The inherited endpoint chart reuses one retained original Gram-isometry certificate. -/
private def identityChange := Gram.Isometry.identity metric identityMap rfl

/-- The actual edge endpoint retains its original corner and the separate positive fraction on its outgoing ray. -/
private def endpoint : Metric.Sector.Isometry (Metric.Sector.ofCorner original.first)
    (Metric.Sector.ofCorner edgeSplit.first.first) :=
  Metric.Sector.Isometry.ofRays identityMap identityChange segment.fraction 1 segment.positive (by decide)
    (by
      change edgeSplit.first.first.left = _
      dsimp only [Metric.Sector.ofCorner, Metric.Sector.corner]
      have matrix : identityMap.matrix = Matrix2.identity := rfl
      rewrite [edgeSplit.first.first.left_eq, original.first.left_eq, matrix, Point.Vector.transform_identity]
      exact segment.first_displacement)
    (by
      change edgeSplit.first.first.right = _
      dsimp only [Metric.Sector.ofCorner, Metric.Sector.corner]
      have matrix : identityMap.matrix = Matrix2.identity := rfl
      rewrite [edgeSplit.first.first.right_eq, original.first.right_eq, matrix, Point.Vector.transform_identity]
      apply Point.ext <;> dsimp only <;> ring1)

/-- The actual endpoint correspondence preserves the original half-open sector at every vector. -/
example (vector : Point Rational) :
    Plane.Sector.Contains edgeSplit.first.first.left edgeSplit.first.first.right
        (Point.Vector.transform identityMap.matrix vector) ↔
      Plane.Sector.Contains original.first.left original.first.right vector := endpoint.contains vector

/-- The same retained endpoint correspondence derives its full lifted reading from its actual rays. -/
example : (Metric.Sector.ofCorner edgeSplit.first.first).lifted positive =
    Lifted.transport identityChange.parameterMap identityChange.positive positive.2
      ((Metric.Sector.ofCorner original.first).lifted positive) := endpoint.lifted positive positive

/-- Every original face-sector lookup adopts the same original outgoing cached vector. -/
example (position : Fin 3) : (originalFace.sector position).corner.left =
    originalFace.triangle.edgeVectorAt position := originalFace.sector_left position

/-- The old first corner retains its exact original ancestry in the actual two-child cut tree. -/
private def firstCut := Metric.Sector.Refinement.split original.first insertion.first.first insertion.third.second

/-- Every actual cut-tree leaf pair is geometrically disjoint, independently of lifted evaluation. -/
example : [Metric.Sector.ofCorner insertion.first.first, Metric.Sector.ofCorner insertion.third.second].Pairwise
    Metric.Sector.Disjoint := firstCut.pairwise_disjoint

/-- The actual old-corner cut tree preserves its full lifted turn and its original cached corner. -/
example : Lifted.sum positive.2 (Metric.Sector.lifted positive)
    [Metric.Sector.ofCorner insertion.first.first, Metric.Sector.ofCorner insertion.third.second] =
      (Metric.Sector.ofCorner original.first).lifted positive := firstCut.lifted_sum positive

end TestPurelib.Geometry.TriangleSubdivision
