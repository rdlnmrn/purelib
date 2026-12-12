module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.WalkFaceAssignments
public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace

open Purelib.Roots.SquareRoot.Continuation

open Purelib

open Purelib.Geometry

open Purelib.Polynomial.Geometry

open Purelib.Curves.Hyperelliptic.Meshes

open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition


open Purelib.Topology.Polygon

@[expose] public section

/-!
# Face assignments indexed by the actual retained segment decomposition

Zipping geometry onto a preparation preserves the original cached segments
and owner handoffs literally. No root transport or re-preparation is needed.
The output retains one lifted-face occurrence for every original segment.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFaceSegments

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open _root_.Purelib.Polynomial.Geometry (ClearPath)
open _root_.Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels (PreparedPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition (CoveredSegment)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition.PreparedPath (CoveredSegments)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh.LiftedMesh (SegmentFace PathFaces)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Purelib.Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {vertices :
    Purelib.Roots.SquareRoot.Grid.LiftedVertices.VertexBank bank.grid} {edges :
    Purelib.Roots.SquareRoot.Grid.RootEdgeBank frames}
  {faces : PuncturedFaces bank}

/-- Face placements indexed by the actual retained preparation segments.

Each original segment keeps its cached preparation and owner handoff, together with its original lifted-face occurrence.
-/
inductive AssignedSegments (mesh : GridLiftedMesh.LiftedMesh vertices edges faces) {ambient :
  Rational.Box} :
    {start finish : Data.Gaussian.Basic.Canonical} → {path : Polynomial.Geometry.ClearPath curve.polynomial ambient
      start finish}
      →
      {owner : SquareRootContinuationChain.Owner (curve.polynomial.eval start)} → {prepared :
        PreparedClearPathModels.PreparedPath path owner} →
        PreparedPath.CoveredSegments prepared → Type
  /-- The empty original preparation retains no face placements. -/ | nil (point : Data.Gaussian.Basic.Canonical) (owner
    : SquareRootContinuationChain.Owner (curve.polynomial.eval point)) :
    AssignedSegments mesh (.nil point owner)
  /-- Retain the original prepared head segment's face placement and the exact prepared tail. -/ | cons {start middle
    finish : Data.Gaussian.Basic.Canonical} {head : ClearPath.ClearSegment curve.polynomial ambient start middle}
      {tail : Polynomial.Geometry.ClearPath curve.polynomial ambient middle finish} {owner :
        SquareRootContinuationChain.Owner
        (curve.polynomial.eval start)}
      {first : PreparedPathDecomposition.CoveredSegment head owner} {rest : PreparedClearPathModels.PreparedPath tail
        first.traced.finishOwner}
      {remaining : PreparedPath.CoveredSegments rest}
      (placement : LiftedMesh.SegmentFace mesh head) (assigned :
        AssignedSegments mesh remaining) :
      AssignedSegments mesh (.cons first
        remaining)

constructive_injectivity AssignedSegments

namespace AssignedSegments

variable {mesh : LiftedMesh vertices edges faces} {ambient :
  Purelib.Geometry.Rational.Box}

section Fold

universe u

variable {motive : ∀ {start finish : Gaussian}
    {path : Polynomial.Geometry.ClearPath curve.polynomial ambient start finish}
    {owner : Owner (curve.polynomial.eval start)} {prepared : PreparedPath path owner}
    {pieces : PreparedPath.CoveredSegments prepared}, AssignedSegments mesh pieces → Type u}

/-- Fold the original face assignments with their exact prepared indices and a delayed original tail.

The algebra receives the retained placement and unchanged assigned suffix.
Delaying its result lets a function-valued consumer read the original head
comparison and source caches before requesting the suffix computation.
-/
def fold
    (empty : ∀ (point : Gaussian) (owner : Owner (curve.polynomial.eval point)),
      motive (.nil point owner))
    (step : ∀ {start middle finish : Gaussian}
      {head : ClearPath.ClearSegment curve.polynomial ambient start middle}
      {tail : Polynomial.Geometry.ClearPath curve.polynomial ambient middle finish}
      {owner : Owner (curve.polynomial.eval start)} {first : CoveredSegment head owner}
      {rest : PreparedPath tail first.traced.finishOwner} {remaining : PreparedPath.CoveredSegments rest}
      (placement : SegmentFace mesh head) (assigned : AssignedSegments mesh remaining),
      (Unit → motive assigned) → motive (.cons placement assigned)) :
    ∀ {start finish : Gaussian}
      {path : Polynomial.Geometry.ClearPath curve.polynomial ambient start finish}
      {owner : Owner (curve.polynomial.eval start)} {prepared : PreparedPath path owner}
      {pieces : PreparedPath.CoveredSegments prepared} (assigned : AssignedSegments mesh pieces), motive assigned
  | _, _, _, _, _, _, .nil point owner => empty point owner
  | _, _, _, _, _, _, .cons placement remaining =>
      step placement remaining (fun _ => fold empty step remaining)
termination_by structural _ _ _ _ _ _ assigned => assigned

end Fold

/-- Attach the original path's face placements to its retained preparation decomposition without rebuilding segments or
roots. -/
def build : ∀ {start finish : Data.Gaussian.Basic.Canonical} {path : Polynomial.Geometry.ClearPath curve.polynomial
  ambient start
  finish}
    {owner : SquareRootContinuationChain.Owner (curve.polynomial.eval start)} {prepared :
      PreparedClearPathModels.PreparedPath path owner} (pieces : PreparedPath.CoveredSegments prepared),
      LiftedMesh.PathFaces mesh path → Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFaceSegments.AssignedSegments
        mesh pieces
  | _, _, _, _, _, .nil point owner, .nil _ => .nil point owner
  | _, _, _, _, _, .cons _ rest, geometry => by
      cases geometry with
      | cons first tail =>
        exact .cons first (build
          rest tail)

/-- Read the retained oriented vertex-bank edges in the original preparation order. -/
def indexed : ∀ {start finish : Data.Gaussian.Basic.Canonical} {path : Polynomial.Geometry.ClearPath curve.polynomial
  ambient
  start finish}
    {owner : SquareRootContinuationChain.Owner (curve.polynomial.eval start)} {prepared :
      PreparedClearPathModels.PreparedPath path owner} {pieces : PreparedPath.CoveredSegments prepared},
      Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFaceSegments.AssignedSegments mesh pieces → List
        (Stokes.OrientedEdge vertices.count)
  | _, _, _, _, _, _, .nil _ _ => []
  | _, _, _, _, _, _, .cons first tail => first.indexed :: tail.indexed

/-- Attaching face placements preserves exactly the original path assignment's indexed edges. -/
theorem build_indexed : ∀ {start finish : Data.Gaussian.Basic.Canonical} {path : Polynomial.Geometry.ClearPath
  curve.polynomial
  ambient start finish}
    {owner : SquareRootContinuationChain.Owner (curve.polynomial.eval start)} {prepared :
      PreparedClearPathModels.PreparedPath path owner} (pieces : PreparedPath.CoveredSegments prepared)
    (geometry : LiftedMesh.PathFaces mesh path),
      (build pieces geometry).indexed =
      geometry.indexed
  | _, _, _, _, _, .nil _ _, .nil _ => rfl
  | _, _, _, _, _, .cons _ rest, geometry => by
      cases geometry with
      | cons first tail =>
        exact congrArg (List.cons first.indexed)
          (build_indexed rest
          tail)

/-- There is one retained indexed edge for each actual preparation segment. -/
theorem indexed_length : ∀ {start finish : Data.Gaussian.Basic.Canonical} {path : Polynomial.Geometry.ClearPath
  curve.polynomial
  ambient start finish}
    {owner : SquareRootContinuationChain.Owner (curve.polynomial.eval start)} {prepared :
      PreparedClearPathModels.PreparedPath path owner} {pieces : PreparedPath.CoveredSegments prepared}
    (assigned : Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFaceSegments.AssignedSegments mesh pieces),
      assigned.indexed.length = pieces.count
  | _, _, _, _, _, _, .nil _ _ => rfl
  | _, _, _, _, _, _, .cons _ tail => by
      change tail.indexed.length + 1 = 1 + _
      rw [tail.indexed_length, Nat.add_comm]

end AssignedSegments
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFaceSegments
