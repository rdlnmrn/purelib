module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Content
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
public import Purelib.Integration.Surface.PreparedSurfaceCoercivity
public import Purelib.Curves.Hyperelliptic.Topology.PreparedSurfacePartitions
public import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Geometry.Triangles.SignedArea
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Integration.Surface

public section

/-!
# Triangulated cached box partitions for Riemann surface energy bounds

Pairs a cached `PreparedSurfacePartitions.BoxPartition` with the shared-index
coordinate triangulation of its leaf triangles and exposes the geometric,
orientation, area, and affine-surface-sample bridges.
-/

namespace Purelib.Curves.Hyperelliptic.Topology

open Purelib.Algebra
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
  (boxTriangles boxTriangles_length boxTriangles_positive boxTriangles_areaSum
   coordinateArea sumTriangleAreas sumTriangleAreas_eq_sumFin triangle_in_leaf)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Surface.PreparedSurfaceCoercivity (AffineSurfaceSample)
open Purelib.Topology.Mesh (CoordinateTriangulation)

/-- Cache a coordinate-realized, incidence-certified triangulation of a specific geometric partition. The existing
partition is reused unchanged.

The original partition remains the source of every retained leaf triangle. The coordinate triangulation indexes exactly
that ordered list and retains its geometric and incidence certificates without substituting a new partition. -/
structure TriangulatedPartition (depth : Nat) where
  /-- The original cached box partition at the specified depth. -/ partition : PreparedSurfacePartitions.BoxPartition
    depth
  /-- A shared-index triangulation of exactly the triangles of the retained leaves. -/ mesh :
    CoordinateTriangulation (boxTriangles partition.leaves)

constructive_injectivity TriangulatedPartition

namespace TriangulatedPartition

variable {depth : Nat}

/-- Construct and cache the coordinate-realized triangulation of an existing box partition. -/
@[expose] def build (partition : PreparedSurfacePartitions.BoxPartition depth) :
    TriangulatedPartition depth :=
  ⟨partition, CoordinateTriangulation.build (boxTriangles partition.leaves)⟩

/-- A depth-n partition has two times four to the n retained triangle faces. -/
theorem faceCount_eq (surface : TriangulatedPartition depth) :
    (boxTriangles surface.partition.leaves).length = 2 * 4 ^ depth := by
  rw [boxTriangles_length, surface.partition.length_eq]

/-- Every retained face lies in the parent box, and its two displacements from the first vertex obey the cached leaf
diagonal bound. -/
theorem face_geometry {depth : Nat} (mesh : TriangulatedPartition depth)
    (face : Fin (boxTriangles mesh.partition.leaves).length) :
    mesh.partition.parent.Contains (mesh.mesh.coordinate (mesh.mesh.triangulation.faces face).first) ∧
    mesh.partition.parent.Contains (mesh.mesh.coordinate (mesh.mesh.triangulation.faces face).second) ∧
    mesh.partition.parent.Contains (mesh.mesh.coordinate (mesh.mesh.triangulation.faces face).third) ∧
    Data.Gaussian.Norm.Basic.normSq (mesh.mesh.coordinate (mesh.mesh.triangulation.faces face).second -
      mesh.mesh.coordinate (mesh.mesh.triangulation.faces face).first) ≤ mesh.partition.leafDiagonalSq ∧
    Data.Gaussian.Norm.Basic.normSq (mesh.mesh.coordinate (mesh.mesh.triangulation.faces face).third -
      mesh.mesh.coordinate (mesh.mesh.triangulation.faces face).first) ≤ mesh.partition.leafDiagonalSq := by
  have coordinates := mesh.mesh.face_coordinates face
  rw [coordinates.1, coordinates.2.1, coordinates.2.2]
  obtain ⟨leaf, member, first, second, third⟩ := triangle_in_leaf
    mesh.partition.leaves (List.getElem_mem _)
  have refines : leaf.Refines mesh.partition.parent := by
    apply PreparedBoxPartitions.cells_refine depth mesh.partition.parent
    rw [← mesh.partition.leaves_eq]
    exact member
  have diameterEq : leaf.diagonalSq = mesh.partition.leafDiagonalSq := by
    rw [mesh.partition.leafDiagonalSq_eq]
    apply PreparedBoxPartitions.cells_diagonalSq depth mesh.partition.parent
    rw [← mesh.partition.leaves_eq]
    exact member
  exact ⟨refines.contains first, refines.contains second, refines.contains third,
    (Rational.Box.normSq_sub_le_diagonalSq second first).trans_eq diameterEq,
    (Rational.Box.normSq_sub_le_diagonalSq third first).trans_eq diameterEq⟩

/-- The indexed face area equals the coordinate triangle area in the retained list. -/
theorem faceArea_eq (surface : TriangulatedPartition depth)
    (index : Fin (boxTriangles surface.partition.leaves).length) :
    coordinateTriangleArea
        (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first)
        (surface.mesh.coordinate (surface.mesh.triangulation.faces index).second)
        (surface.mesh.coordinate (surface.mesh.triangulation.faces index).third) =
      coordinateArea
        (boxTriangles surface.partition.leaves)[index.val] := by
  have coordinates := surface.mesh.face_coordinates index
  rw [coordinates.1, coordinates.2.1, coordinates.2.2]
  rfl

/-- Every face has strictly positive geometric orientation, not just a positive total which could hide folded or
negatively oriented triangles. -/
theorem faceArea_positive (surface : TriangulatedPartition depth)
    (proper : surface.partition.parent.Proper)
    (index : Fin (boxTriangles surface.partition.leaves).length) :
    0 < coordinateTriangleArea
        (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first)
        (surface.mesh.coordinate (surface.mesh.triangulation.faces index).second)
        (surface.mesh.coordinate (surface.mesh.triangulation.faces index).third) := by
  rw [surface.faceArea_eq]
  apply boxTriangles_positive surface.partition.leaves ?_
    (List.getElem_mem _)
  intro box member
  apply PreparedBoxPartitions.cells_proper depth proper
  rw [<- surface.partition.leaves_eq]
  exact member

/-- Shared indexing and internal-edge cancellation preserve the exact area of the original observation rectangle at
every finite refinement. -/
theorem areaSum_eq (surface : TriangulatedPartition depth) :
    FiniteSum.Fin.sumFin (fun index => coordinateTriangleArea
        (surface.mesh.coordinate (surface.mesh.triangulation.faces index).first)
        (surface.mesh.coordinate (surface.mesh.triangulation.faces index).second)
        (surface.mesh.coordinate (surface.mesh.triangulation.faces index).third)) = surface.partition.area := by
  calc
    _ = FiniteSum.Fin.sumFin (fun index : Fin (boxTriangles
      surface.partition.leaves).length =>
        coordinateArea
          (boxTriangles surface.partition.leaves)[index.val]) :=
      FiniteSum.Fin.sumFin_congr surface.faceArea_eq
    _ = sumTriangleAreas (boxTriangles surface.partition.leaves) :=
      (sumTriangleAreas_eq_sumFin _).symm
    _ = PreparedBoxPartitions.sumCells Content.boxContent surface.partition.leaves :=
      boxTriangles_areaSum _
    _ = _ := surface.partition.totalArea_eq

/-- All geometric and incidence inputs to the error-controlled Stokes layer are now constructed. Primitive samples and
differential coefficients are separate finite analytic inputs; their local budgets are computed automatically. -/
@[expose] def affineSample (surface : TriangulatedPartition depth)
    (primitive : Fin surface.mesh.vertices.length -> Data.Gaussian.Basic.Canonical)
    (coefficient : Fin (boxTriangles
      surface.partition.leaves).length -> Data.Gaussian.Basic.Canonical)
    (radius : Fraction.Rational) (positive : 0 < radius) :
    PreparedSurfaceCoercivity.AffineSurfaceSample surface.mesh.vertices.length
      (boxTriangles surface.partition.leaves).length :=
  AffineSurfaceSample.ofVertices
    surface.mesh.triangulation surface.mesh.coordinate primitive coefficient radius positive

end TriangulatedPartition

end Purelib.Curves.Hyperelliptic.Topology
