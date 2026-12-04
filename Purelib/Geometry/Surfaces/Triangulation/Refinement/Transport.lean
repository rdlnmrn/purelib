module

public import Purelib.Geometry.Surfaces.Triangulation.Refinement
public import Purelib.Geometry.Surfaces.Triangulation.Realization.Relabeling
public import Purelib.Geometry.Surfaces.Triangulation.Realization.Isometry
import Purelib.Data.Rat.Fraction.Field

/-!
# Geometric corner refinement through original relabelings and chart isometries

Both operations retain singleton ordered fibers. Relabeling uses the exact
unchanged original caches; chart transport uses the actual supplied matrix,
Gram isometry and both cached ray readbacks at every original occurrence.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)
open Purelib.Topology.Surface.Triangulation renaming Corner → OwnerCorner
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Triangles
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat

variable {vertexCount faceCount targetVertexCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner}
  {orders : VectorData (LinkOrder owner) vertexCount} {surface : Manifold gluing orders}
  {inputs : VectorData FaceData faceCount} {original : Realization surface inputs}

/-- Each relabeled original corner retains its same original cached rays through a retained identity isometry. -/
@[expose] def relabel (original : Realization surface inputs) (vertices : Bijection vertexCount targetVertexCount) :
    Refinement original.bank (original.relabel vertices) :=
  ofCorners (fun occurrence => [occurrence.map vertices.forward]) (fun occurrence =>
    .original (occurrence.map vertices.forward)
      (Metric.Sector.Isometry.ofScaled rfl 1 1 (by decide) (by decide)
        (by
          rewrite [Face.sector_left, Realization.relabel_face]
          rewrite (config := {transparency := .default}) [Face.reindex_triangle, Face.sector_left]
          apply Point.ext <;> exact (Fraction.one_mul _).symm)
        (by
          rewrite [Face.sector_right, Realization.relabel_face]
          rewrite (config := {transparency := .default}) [Face.reindex_triangle, Face.sector_right]
          apply Point.ext <;> exact (Fraction.one_mul _).symm)))

/-- Relabeling reads the same actual original singleton occurrence with its original face and cyclic position. -/
theorem relabel_fiber (vertices : Bijection vertexCount targetVertexCount) (occurrence : OwnerCorner owner) :
    (relabel original vertices).fiber occurrence = [occurrence.map vertices.forward] :=
  ofCorners_fiber _ _ occurrence

variable {targetInputs : VectorData FaceData faceCount}
  {maps : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector (fun index => Gram.Isometry (inputs index).form (targetInputs index).form (maps index))}
  {shifts : VectorData (Point Rational) faceCount}

/-- Each original corner follows its actual retained whole-chart isometry into the same original target occurrence. -/
@[expose] def rechart (comparison : Realization.Isometry original targetInputs maps changes shifts) :
    Refinement original.bank comparison.realization :=
  ofCorners (fun occurrence => [occurrence]) (fun occurrence =>
    .original occurrence
      (Metric.Sector.Isometry.ofRays (maps occurrence.face) (changes.get occurrence.face)
        1 1 (by decide) (by decide)
        (by
          rewrite [Face.sector_left, comparison.face_edgeVector, Face.sector_left]
          apply Point.ext <;> exact (Fraction.one_mul _).symm)
        (by
          rewrite [Face.sector_right, comparison.face_rightVector, Face.sector_right]
          apply Point.ext <;> exact (Fraction.one_mul _).symm)))

/-- Actual whole-chart transport keeps each same original singleton face-corner occurrence. -/
theorem rechart_fiber (comparison : Realization.Isometry original targetInputs maps changes shifts)
    (occurrence : OwnerCorner owner) : (rechart comparison).fiber occurrence = [occurrence] :=
  ofCorners_fiber _ _ occurrence

end Purelib.Geometry.Surfaces.Triangulation.Refinement
