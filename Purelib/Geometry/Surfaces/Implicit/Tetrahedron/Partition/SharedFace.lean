module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.SharedFace
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock

/-!
# Representation agreement in a checked tetrahedral partition

Every original pair has a checked intersection. Two admitted
representations of the same rational source zero therefore have the
same crossing clock, even if they use different leaf or vertex orders.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.FiberLocation

open Purelib.Data.Gaussian.RationalEmbedding (realPoint_re)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3} {point : Fin 3 → Rational}
  {volume : SectionVolume equation partition}

/-- The original fiber endpoints and every finite clock agree at a common original point. -/
private theorem sharedFiber (faces : CheckedFaces partition) (proper : box.Proper)
    (left right : FiberLocation volume point) :
    let first := left.tetrahedron.barycentric.fiber left.readings.label left.mixed
    let last := right.tetrahedron.barycentric.fiber right.readings.label right.mixed
    let vertices := (partition.leaves.get left.leaf).tetrahedronVertices left.tetrahedron.index
    let others := (partition.leaves.get right.leaf).tetrahedronVertices right.tetrahedron.index
    first.first.position vertices = last.first.position others ∧
      first.last.position vertices = last.last.position others ∧
      ∀ depth : Nat, (left.admitted.faceSigns.clockApproximation left.tetrahedron.barycentric left.mixed).sample depth =
        (right.admitted.faceSigns.clockApproximation right.tetrahedron.barycentric right.mixed).sample depth := by
  have face := faces (Fin.mkDivMod left.leaf left.tetrahedron.index)
    (Fin.mkDivMod right.leaf right.tetrahedron.index)
  rw [vertices_mkDivMod, vertices_mkDivMod] at face
  have leftProper := partition.leaf_proper proper (List.getElem_mem left.leaf.isLt)
  have common := left.tetrahedron.readback.trans right.tetrahedron.readback.symm
  exact left.admitted.sharedFace_agrees right.admitted leftProper face common left.mixed right.mixed

/-- Both physical fiber endpoints of an original shared-face point have the same Cartesian coordinates.

The two representations retain their actual original tetrahedron indices
and barycentric weights. The normalized endpoints read the same original
spatial segment in their shared positive orientation.
-/
public theorem sharedEndpointCoordinates (faces : CheckedFaces partition) (proper : box.Proper)
    (left right : FiberLocation volume point) :
    let first := left.tetrahedron.barycentric.fiber left.readings.label left.mixed
    let last := right.tetrahedron.barycentric.fiber right.readings.label right.mixed
    let firstBox := partition.leaves.get left.leaf
    let lastBox := partition.leaves.get right.leaf
    (∀ axis, first.first.affine (firstBox.tetrahedronCoordinate left.tetrahedron.index axis) =
      last.first.affine (lastBox.tetrahedronCoordinate right.tetrahedron.index axis)) ∧
    (∀ axis, first.last.affine (firstBox.tetrahedronCoordinate left.tetrahedron.index axis) =
      last.last.affine (lastBox.tetrahedronCoordinate right.tetrahedron.index axis)) := by
  let firstBox := partition.leaves.get left.leaf
  let lastBox := partition.leaves.get right.leaf
  let firstIndex := left.tetrahedron.index
  let lastIndex := right.tetrahedron.index
  have same := sharedFiber faces proper left right
  have coordinates {before after : Barycentric}
      (equal : before.position (firstBox.tetrahedronVertices firstIndex) =
        after.position (lastBox.tetrahedronVertices lastIndex)) (axis : Fin 3) :
      before.affine (firstBox.tetrahedronCoordinate firstIndex axis) =
        after.affine (lastBox.tetrahedronCoordinate lastIndex axis) := by
    let first := fun coordinate => before.affine (firstBox.tetrahedronCoordinate firstIndex coordinate)
    let last := fun coordinate => after.affine (lastBox.tetrahedronCoordinate lastIndex coordinate)
    rw [firstBox.tetrahedron_position_eq, lastBox.tetrahedron_position_eq] at equal
    have read := congrArg (fun position => spatialCoordinate position axis) equal
    exact ((spatialCoordinate_assembled first axis).symm.trans read).trans (spatialCoordinate_assembled last axis)
  exact ⟨coordinates same.1, coordinates same.2.1⟩

/-- Two admitted locations of the same input point read the same finite crossing sample clock. -/
public theorem sharedClock (faces : CheckedFaces partition) (proper : box.Proper)
    (left right : FiberLocation volume point) (depth : Nat) :
    (left.admitted.faceSigns.clockApproximation left.tetrahedron.barycentric left.mixed).sample depth =
      (right.admitted.faceSigns.clockApproximation right.tetrahedron.barycentric right.mixed).sample depth :=
  (sharedFiber faces proper left right).2.2 depth

/-- Two admitted locations of the same input point read the same original root sample at every coordinate. -/
public theorem sharedLowerSample (faces : CheckedFaces partition) (proper : box.Proper)
    (left right : FiberLocation volume point) (depth : Nat) (axis : Fin 3) :
    left.lowerSample depth axis = right.lowerSample depth axis := by
  have fiber := sharedFiber faces proper left right
  have clock := congrArg (fun value => value.re) (fiber.2.2 depth)
  rw [FaceSigns.clockApproximation_sample, FaceSigns.clockApproximation_sample, realPoint_re, realPoint_re] at clock
  have first := left.admitted.lowerSample_position left.tetrahedron.barycentric left.mixed depth
  have last := right.admitted.lowerSample_position right.tetrahedron.barycentric right.mixed depth
  dsimp only at fiber first last
  rw [fiber.1, fiber.2.1, clock] at first
  have same := left.lowerSample_position depth |>.symm |>.trans (first.trans last.symm) |>.trans
    (right.lowerSample_position depth)
  have read := congrArg (fun position => spatialCoordinate position axis) same
  rw [spatialCoordinate_assembled, spatialCoordinate_assembled] at read
  exact read

/-- Two admitted locations of the same input point give the same spatial linear projection. -/
public theorem sharedLinearPosition (faces : CheckedFaces partition) (proper : box.Proper)
    (left right : FiberLocation volume point) :
    left.linearPoint.val.position ((partition.leaves.get left.leaf).tetrahedronVertices left.tetrahedron.index) =
      right.linearPoint.val.position
        ((partition.leaves.get right.leaf).tetrahedronVertices right.tetrahedron.index) := by
  have face := faces (Fin.mkDivMod left.leaf left.tetrahedron.index)
    (Fin.mkDivMod right.leaf right.tetrahedron.index)
  rw [vertices_mkDivMod, vertices_mkDivMod] at face
  have leftProper := partition.leaf_proper proper (List.getElem_mem left.leaf.isLt)
  have common := left.tetrahedron.readback.trans right.tetrahedron.readback.symm
  rw [left.linearPoint_eq, right.linearPoint_eq]
  exact left.admitted.sharedFace_linearPosition right.admitted leftProper face common left.mixed right.mixed

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.FiberLocation
