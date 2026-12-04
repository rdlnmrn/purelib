module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionPlane
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Coordinates
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Tactic.Ring

/-! # A direction field from actual original section vertices -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionMesh

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (trianglePosition)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open SectionInput.Prepared (edgeWeights edgeWeights_read)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : SectionInput.Prepared input equation} {proposal : MeshProposal prepared.flat.source}

/-- Blend a rational direction from each actual original vertex along the original face row. -/
public def directionAt (mesh : SectionMesh proposal)
    (directions : Fin proposal.vertexCount → Vector3 Rational)
    (face : Fin prepared.flat.faceCount) (weights : Fin 3 → Rational) : Vector3 Rational :=
  trianglePosition (fun slot => directions (Corner.mk face slot : Corner mesh.owner).vertex) weights

/-- Opposite original edge occurrences give one exact direction at their corresponding clocks.

The source incidence identifies both reversed endpoint vertices.
Each face therefore blends the same retained data along its side,
even when its interior chart uses another coordinate axis.
-/
public theorem directionAt_mate (mesh : SectionMesh proposal)
    (directions : Fin proposal.vertexCount → Vector3 Rational)
    (first last : Corner mesh.owner) (matched : mesh.manifold.incidence.mate first = some last) (time : Rational) :
    mesh.directionAt directions first.face (edgeWeights first.position time) =
      mesh.directionAt directions last.face (edgeWeights last.position (1 - time)) := by
  have mates := mesh.manifold.incidence.mate_edge first last matched
  have start : last.next.vertex = first.vertex := congrArg Stokes.OrientedEdge.finish mates
  have finish : last.vertex = first.next.vertex := congrArg Stokes.OrientedEdge.start mates
  have reverse : 1 - (1 - time) = time := by ring1
  have read (coordinate : Vector3 Rational → Rational) :
      sumFin (fun slot => edgeWeights first.position time slot *
        coordinate (directions (Corner.mk first.face slot : Corner mesh.owner).vertex)) =
      sumFin (fun slot => edgeWeights last.position (1 - time) slot *
        coordinate (directions (Corner.mk last.face slot : Corner mesh.owner).vertex)) := by
    rw [edgeWeights_read, edgeWeights_read]
    change (1 - time) * coordinate (directions first.vertex) + time * coordinate (directions first.next.vertex) =
      (1 - (1 - time)) * coordinate (directions last.vertex) + (1 - time) * coordinate (directions last.next.vertex)
    rw [reverse, start, finish, add_comm]
  exact Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

/-- Assembling precisely the three original coordinate readings retains their original vector. -/
private theorem spatialCoordinate_vector (entry : Vector3 Rational) :
    (⟨spatialCoordinate entry 0, spatialCoordinate entry 1, spatialCoordinate entry 2⟩ : Vector3 Rational) = entry :=
  Vector3.ext rfl rfl rfl

/-- The target's sampled slope on the actual blended direction is the weighted sum of the original corner slopes. -/
public theorem directionAt_slope (mesh : SectionMesh proposal)
    (directions : Fin proposal.vertexCount → Vector3 Rational)
    (face : Fin prepared.flat.faceCount) (weights : Fin 3 → Rational)
    {target : box.Partition} (volume : SectionVolume equation target) (leaf : Fin target.leaves.length)
    (index : Fin 6) :
    volume.affineDirectionalSlope leaf index (spatialCoordinate (mesh.directionAt directions face weights)) =
      sumFin fun slot => weights slot * volume.affineDirectionalSlope leaf index
        (spatialCoordinate (directions (Corner.mk face slot : Corner mesh.owner).vertex)) := by
  let normal := (volume.affineExtensionPlane leaf index).normal
  let corners := fun slot => directions (Corner.mk face slot : Corner mesh.owner).vertex
  have slope (entry : Vector3 Rational) :
      volume.affineDirectionalSlope leaf index (spatialCoordinate entry) = normal.dot entry := by
    rw [← volume.affineExtensionPlane_slope]
    exact congrArg normal.dot (spatialCoordinate_vector entry)
  rw [slope]
  change normal.dot (trianglePosition corners weights) = _
  calc
    _ = sumFin (fun slot => weights slot * normal.dot (corners slot)) := by
      dsimp only [Vector3.dot, trianglePosition]
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr
      intro slot
      ring1
    _ = _ := sumFin_congr fun slot => congrArg (fun value => weights slot * value) (slope (corners slot)).symm

/-- A face keeps strict target transversality when its three original vertex directions are strictly positive there.

A positive common lower bound is taken from the three original sampled
slopes. The convex blend pays that same bound at every closed weight row.
-/
public theorem directionAt_slope_pos (mesh : SectionMesh proposal)
    (directions : Fin proposal.vertexCount → Vector3 Rational)
    (face : Fin prepared.flat.faceCount) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1)
    {target : box.Partition} (volume : SectionVolume equation target) (leaf : Fin target.leaves.length) (index : Fin 6)
    (positive : ∀ slot, 0 < volume.affineDirectionalSlope leaf index
      (spatialCoordinate (directions (Corner.mk face slot : Corner mesh.owner).vertex))) :
    0 < volume.affineDirectionalSlope leaf index (spatialCoordinate (mesh.directionAt directions face weights)) := by
  let slopes (slot : Fin 3) := volume.affineDirectionalSlope leaf index
    (spatialCoordinate (directions (Corner.mk face slot : Corner mesh.owner).vertex))
  let floor := min (slopes 0) (min (slopes 1) (slopes 2))
  have floorPos : 0 < floor := Basic.lt_min (positive 0) (Basic.lt_min (positive 1) (positive 2))
  have lower (slot : Fin 3) : floor ≤ slopes slot := by
    rcases (by decide +kernel : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) slot with rfl | rfl | rfl
    · exact Basic.min_le_left _ _
    · exact (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
    · exact (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have paid := sumFin_le (fun slot => Arithmetic.mul_le_mul_of_nonneg_left_direct (lower slot) (nonnegative slot))
  rw [sumFin_mul_right, total, one_mul] at paid
  rw [mesh.directionAt_slope]
  exact floorPos.trans_le paid

end Purelib.Geometry.Surfaces.Implicit.SectionMesh
