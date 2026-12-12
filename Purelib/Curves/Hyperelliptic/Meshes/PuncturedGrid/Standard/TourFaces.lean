module
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid.Tours
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Roots.SquareRoot.Grid.Walk
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Roots.State.WindingOne.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid
import Purelib.Topology.Chain.PathBoundary

import Purelib.Curves.Hyperelliptic.Branches.BranchConfiguration
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFaceSegments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedOwnerAlignment
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.JumpPaths
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SkeletonFaceAssignments
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Branches.BranchGridPaths
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryClosure
import Purelib.Curves.Hyperelliptic.Integration.PreparedOwnerClosedBridges
import Purelib.Roots.PreparedSheetContinuationCore
import Init.Prelude
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.WalkFaceAssignments
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryGluing
import Purelib.Curves.Hyperelliptic.Topology.PreparedCycleModels

open Purelib.Roots

open Purelib

open Purelib.Approximation

open Purelib.Curves

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Curves.Hyperelliptic.Branches.BranchGridPaths

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.AssignedSegments

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFaceSegments

open Purelib.Geometry

open Purelib.Polynomial.Geometry

open Purelib.Polynomial.Geometry.Grid

open Purelib.Polynomial.Geometry.Grid.FromStates


open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Integration.PreparedOwnerClosedBridges

open Purelib.Curves.Hyperelliptic.Meshes

open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels.PreparedPath

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels.PreparedPath.CoveredSegments

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding

open Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryClosure

open Purelib.Curves.Hyperelliptic.RootContinuation

open Purelib.Curves.Hyperelliptic.Topology

open Purelib.Roots.SquareRoot.Grid

open Purelib.Roots.SquareRoot.Grid.EdgeBank

open Purelib.Roots.State

open Purelib.Topology.Chain

open Purelib.Topology.Polygon

open Purelib.Topology.Surface.Cut.JumpPaths

@[expose] public section

/-!
# Original A/B tour geometry in the shared lifted face bank

The retained owner-closed A/B tours are split on the existing framed grid.
One classification identifies their original starting owner in the shared
frame. Actual edge transport then supplies a closed indexed word and face
assignments for every occurrence. Any retained covered preparation of that
very split path enters the existing local primitive comparisons, preserving
its parent caches and all sheet handoffs.

This is the geometric/owner interface for standard-tour comparison, not yet
an intersection theorem, a cut-chain spanning theorem, or equality with the
legacy independently seeded period names. No new period stream is defined.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourFaces.FramedPuncturedGrid

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain (Owner)
open Purelib.Roots.OwnerTraceReadings (ownerName)
open Purelib.Roots.Continuation.RootOwnerFrames (OwnerSelection)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels (PreparedPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition.PreparedPath (CoveredSegments)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels.PreparedPath.CoveredSegments (
  ParentCaches)
open Purelib.Topology.Polygon.Stokes
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh.LiftedMesh (PathFaces)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFaceSegments (AssignedSegments)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks.LiftedMesh.AssignedSegments (Comparisons)
open Purelib.Topology.Surface.Cut.JumpPaths.CutPath (Supported)
open Purelib.Curves.Hyperelliptic.Branches.BranchGridPaths.Grid (splitTour splitTour_winding)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid (branchGrid_aTour branchGrid_bTour)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid.Grid (ContainsTourVertices)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SkeletonFaceAssignments (walkFaces walkFaces_indexed)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearPath (rawWinding)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {frames : RootFrames base.bank.grid} {vertices :
    LiftedVertices.VertexBank base.bank.grid}
  {edges : Roots.SquareRoot.Grid.RootEdgeBank frames} {mesh :
    LiftedMesh vertices edges base.faces}

/-- The selected shared-frame index certifies the original owner. Face lookups and later analytic requests reuse this
one materialized selection. -/
structure OwnerWalkFaces (mesh : LiftedMesh vertices edges base.faces)
    {start finish : Data.Gaussian.Basic.Canonical} (walk : Walks.Walk base.bank.grid start finish)
    (owner : Owner (curve.polynomial.eval start)) where
  /-- The retained starting point is an actual vertex of the original grid. -/ first :
    ContainsVertex
    base.bank.grid start
  /-- The cached shared-frame sheet of the actual incoming owner. -/ sheet : Fin 2
  /-- The original incoming root name is operationally equivalent to this exact retained frame owner. -/ aligned :
    Nonempty (Gaussian.Equivalence.NamedEquivalent
    (OwnerTraceReadings.ownerName owner) (OwnerTraceReadings.ownerName ((frames.frameAt start first).owners sheet)))
  /-- The cached face assignments for every occurrence of the actual grid walk. -/ geometry : PathFaces mesh
    walk.path
  /-- The assigned indexed edges are exactly those obtained from the retained walk and selected sheet. -/ indexed_eq :
    geometry.indexed = edges.indexedEdges vertices walk sheet

constructive_injectivity OwnerWalkFaces

namespace OwnerWalkFaces

variable {start finish : Data.Gaussian.Basic.Canonical} {walk : Walks.Walk
  base.bank.grid start finish}
  {owner : Owner (curve.polynomial.eval start)}

/-- Attach actual walk-face geometry to a supplied retained starting-sheet agreement. -/
def ofSheet (mesh : LiftedMesh vertices edges base.faces)
    (walk : Walks.Walk base.bank.grid start finish) (first : ContainsVertex
      base.bank.grid start)
    (sheet : Fin 2) (aligned : Nonempty (Gaussian.Equivalence.NamedEquivalent
      (OwnerTraceReadings.ownerName owner) (OwnerTraceReadings.ownerName ((frames.frameAt start first).owners sheet))))
        : OwnerWalkFaces mesh walk
        owner :=
  ⟨first, sheet, aligned, SkeletonFaceAssignments.walkFaces mesh walk sheet, SkeletonFaceAssignments.walkFaces_indexed
    mesh walk sheet⟩

/-- Reuse a cached owner selection when constructing the actual walk-face assignments. -/
def ofSelection (mesh : LiftedMesh vertices edges base.faces)
    (walk : Walks.Walk base.bank.grid start finish) (first : ContainsVertex
      base.bank.grid start)
    (selection : OwnerSelection (frames.frameAt start first).owners owner) :
      OwnerWalkFaces mesh walk owner :=
  OwnerWalkFaces.ofSheet mesh walk
    first selection.index ⟨selection.equivalent⟩

/-- Classify the incoming owner once and cache its actual walk-face assignments. -/
def build (mesh : LiftedMesh vertices edges base.faces)
    (walk : Walks.Walk base.bank.grid start finish) (first : ContainsVertex
      base.bank.grid start)
    (owner : Owner (curve.polynomial.eval start)) :
      OwnerWalkFaces mesh walk owner :=
  OwnerWalkFaces.ofSelection mesh walk
    first ((frames.frameAt start first).select owner)

/-- Reindex the SAME complete face cache along equality of its actual retained walk.

The incoming Owner and both endpoints remain the originals. No selection,
face assignment, root frame or indexed edge word is constructed again.
-/
def castWalk {first last : Walks.Walk base.bank.grid start finish} (same : first = last)
    (faces : OwnerWalkFaces mesh first owner) : OwnerWalkFaces mesh last owner := by
  cases same
  exact faces

/-- Whole-walk transport keeps the entire original face/selection cache heterogeneously. -/
theorem castWalk_heq {first last : Walks.Walk base.bank.grid start finish} (same : first = last)
    (faces : OwnerWalkFaces mesh first owner) : HEq (castWalk same faces) faces := by
  cases same
  rfl

/-- Whole-walk transport preserves the original selected shared-frame sheet. -/
theorem castWalk_sheet {first last : Walks.Walk base.bank.grid start finish} (same : first = last)
    (faces : OwnerWalkFaces mesh first owner) : (castWalk same faces).sheet = faces.sheet := by
  cases same
  rfl

/-- The retained indexed face word has exactly the original walk's edge count. -/
theorem count (faces : OwnerWalkFaces
  mesh walk owner) : faces.geometry.indexed.length = walk.edgeCount := by
  rw [faces.indexed_eq, edges.indexedEdges_length]

/-- Every retained indexed edge occurrence belongs to an actual lifted triangle in one orientation. -/
theorem supported (faces :
  OwnerWalkFaces mesh walk owner) :
    Supported (Stokes.triangleEdgeOccurrences mesh.triangulation.faces) faces.geometry.indexed := by
  rw [faces.indexed_eq]
  exact SkeletonFaceAssignments.indexedWalk_supported mesh walk faces.sheet

/-- The actual retained face word has its original source and grid-transported terminal vertices.

Both vertex memberships belong to the same stored grid. The indexed-word
readback transports the existing edge-bank endpoint certificate to this
unchanged ordered face assignment.
-/
theorem endpoints (faces : OwnerWalkFaces mesh walk owner)
    (last : ContainsVertex base.bank.grid finish) :
    PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish faces.geometry.indexed
      (vertices.index start faces.first faces.sheet)
      (vertices.index finish last (EdgeBank.RootEdgeBank.target edges walk faces.sheet)) := by
  rewrite [faces.indexed_eq]
  exact edges.indexedEdges_endpoints vertices walk faces.first last faces.sheet

/-- A coordinate loop closes on its original root sheet only after paying the actual even-winding obligation. Canonical
A and B below discharge it. -/
theorem closed {point : Data.Gaussian.Basic.Canonical} {walk : Walks.Walk base.bank.grid point point}
    {owner : Owner (curve.polynomial.eval point)} (faces :
      OwnerWalkFaces mesh walk owner)
    (turns : Int) (winding : ClearPath.rawWinding walk.path = 8 * turns) :
    PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish faces.geometry.indexed
      (vertices.index point faces.first faces.sheet) (vertices.index point faces.first faces.sheet) := by
  exact (faces.endpoints faces.first).castFinish
    (congrArg (vertices.index point faces.first)
      (RootEdgeBank.target_even edges (BranchCellBank.referenceAt base.bank.toBranchCellBank point faces.first).toLoop
        walk faces.first turns winding faces.sheet))

variable {prepared : Paths.PreparedClearPathModels.PreparedPath walk.path owner}

/-- Attach geometry to the supplied preparation, with no re-preparation. -/
def assign (faces : OwnerWalkFaces mesh
  walk owner) (pieces : PreparedPath.CoveredSegments prepared) : PreparedFaceSegments.AssignedSegments mesh pieces :=
  AssignedSegments.build pieces faces.geometry

/-- Assigning the supplied covered segments preserves the actual indexed face word. -/
theorem assign_indexed (faces :
  OwnerWalkFaces mesh walk owner)
  (pieces : PreparedPath.CoveredSegments prepared) :
    (faces.assign pieces).indexed = faces.geometry.indexed := AssignedSegments.build_indexed pieces faces.geometry

/-- The covered segments retain the incoming-owner alignments induced by the original selected sheet. -/
theorem ownersAligned (faces :
  OwnerWalkFaces mesh walk owner)
  (pieces : PreparedPath.CoveredSegments prepared) :
    (faces.assign pieces).OwnersAligned :=
  AssignedSegments.ownersAligned_of_indexed mesh walk faces.sheet faces.first (faces.assign pieces)
    ((faces.assign_indexed pieces).trans faces.indexed_eq) faces.aligned

/-- The literal supplied covered walk finishes on the actual grid-transported sheet.

The original selected starting sheet is retained. Segment decomposition and
its cached terminal-owner equality supply the result without re-preparing
the walk or selecting its finishing owner again.
-/
theorem finishAligned (faces : OwnerWalkFaces mesh walk owner)
    (last : ContainsVertex base.bank.grid finish)
    (covered : PreparedPathPrimitiveCover.PreparedClearPathModels.CoveredTracedPath walk.path owner) :
    Nonempty (Gaussian.Equivalence.NamedEquivalent (ownerName covered.traced.finishOwner)
      (ownerName ((frames.frameAt finish last).owners
        (EdgeBank.RootEdgeBank.target edges walk faces.sheet)))) := by
  let pieces := PreparedPathDecomposition.CoveredTracedPath.segments covered
  obtain ⟨equivalent⟩ := AssignedSegments.finishAligned_of_indexed mesh walk faces.sheet faces.first last
    (faces.assign pieces) ((faces.assign_indexed pieces).trans faces.indexed_eq) faces.aligned
  exact ⟨Gaussian.Equivalence.NamedEquivalent.transport
    (congrArg ownerName covered.traced.finishOwner_eq).symm rfl equivalent⟩

/-- An actual covered head and its signed handoff identify the two retained frame indices.

The original covered path supplies its terminal-owner alignment. The
following assignment keeps its own actual incoming owner and selected
sheet; the supplied operational handoff and original frame distinguish
those retained indices without another root selection.
-/
theorem target_eq
    (left : OwnerWalkFaces mesh walk owner)
    {lastPoint : Data.Gaussian.Basic.Canonical}
    {next : Walks.Walk base.bank.grid finish lastPoint}
    {nextOwner : Owner (curve.polynomial.eval finish)}
    (right : OwnerWalkFaces mesh next nextOwner)
    (covered : PreparedPathPrimitiveCover.PreparedClearPathModels.CoveredTracedPath walk.path owner)
    (related : Nonempty (Gaussian.Equivalence.NamedEquivalent
      (ownerName covered.traced.finishOwner) (ownerName nextOwner))) :
    EdgeBank.RootEdgeBank.target edges walk left.sheet = right.sheet := by
  obtain ⟨finished⟩ := left.finishAligned right.first covered
  obtain ⟨handoff⟩ := related
  obtain ⟨entered⟩ := right.aligned
  exact (frames.frameAt finish right.first).distinguish _ _ (finished.symm.trans (handoff.trans entered))

/-- Two retained walk-face words append on the sheet supplied by their actual endpoint-owner comparison.

The first covered walk's cached finish is compared with the second actual
incoming Owner. Its derived terminal alignment identifies the retained
sheets, so concatenation preserves both original indexed occurrence lists.
-/
theorem append_indexed
    (left : OwnerWalkFaces mesh walk owner)
    {lastPoint : Data.Gaussian.Basic.Canonical}
    {next : Walks.Walk base.bank.grid finish lastPoint}
    {nextOwner : Owner (curve.polynomial.eval finish)}
    (right : OwnerWalkFaces mesh next nextOwner)
    (covered : PreparedPathPrimitiveCover.PreparedClearPathModels.CoveredTracedPath walk.path owner)
    (related : Nonempty (Gaussian.Equivalence.NamedEquivalent
      (ownerName covered.traced.finishOwner) (ownerName nextOwner))) :
    left.geometry.indexed ++ right.geometry.indexed =
      edges.indexedEdges vertices (walk.append next) left.sheet := by
  rewrite [edges.indexedEdges_append, left.target_eq right covered related]
  exact congrArg₂ List.append left.indexed_eq right.indexed_eq

/-- Concatenate two retained owner-walk assignments using their actual covered-head endpoint relation.

The original head and tail keep their complete face placements. The same
covered head and supplied endpoint comparison derive their sheet join;
the first incoming Owner, membership, selected sheet and cached alignment
are retained literally. Neither path, face lookup nor root selection is
prepared again.
-/
def append (left : OwnerWalkFaces mesh walk owner)
    {lastPoint : Data.Gaussian.Basic.Canonical}
    {next : Walks.Walk base.bank.grid finish lastPoint}
    {nextOwner : Owner (curve.polynomial.eval finish)}
    (right : OwnerWalkFaces mesh next nextOwner)
    (covered : PreparedPathPrimitiveCover.PreparedClearPathModels.CoveredTracedPath walk.path owner)
    (related : Nonempty (Gaussian.Equivalence.NamedEquivalent
      (ownerName covered.traced.finishOwner) (ownerName nextOwner))) :
    OwnerWalkFaces mesh (walk.append next) owner :=
  let joined := PathFaces.append left.geometry right.geometry
  let same := joined.1.property.trans (Walks.Walk.path_append walk next).symm
  { first := left.first
    sheet := left.sheet
    aligned := left.aligned
    geometry := Eq.mp (congrArg (PathFaces mesh) same) joined.2
    indexed_eq := (PathFaces.indexed_transport same joined.2).trans
      ((PathFaces.indexed_append left.geometry right.geometry).trans
        (left.append_indexed right covered related)) }

/-- Owner-walk concatenation retains the identical source-vertex membership. -/
theorem append_first (left : OwnerWalkFaces mesh walk owner)
    {lastPoint : Data.Gaussian.Basic.Canonical} {next : Walks.Walk base.bank.grid finish lastPoint}
    {nextOwner : Owner (curve.polynomial.eval finish)} (right : OwnerWalkFaces mesh next nextOwner)
    (covered : PreparedPathPrimitiveCover.PreparedClearPathModels.CoveredTracedPath walk.path owner)
    (related : Nonempty (Gaussian.Equivalence.NamedEquivalent
      (ownerName covered.traced.finishOwner) (ownerName nextOwner))) :
    (left.append right covered related).first = left.first := (rfl)

/-- Owner-walk concatenation retains the actual original selected starting sheet. -/
theorem append_sheet (left : OwnerWalkFaces mesh walk owner)
    {lastPoint : Data.Gaussian.Basic.Canonical} {next : Walks.Walk base.bank.grid finish lastPoint}
    {nextOwner : Owner (curve.polynomial.eval finish)} (right : OwnerWalkFaces mesh next nextOwner)
    (covered : PreparedPathPrimitiveCover.PreparedClearPathModels.CoveredTracedPath walk.path owner)
    (related : Nonempty (Gaussian.Equivalence.NamedEquivalent
      (ownerName covered.traced.finishOwner) (ownerName nextOwner))) :
    (left.append right covered related).sheet = left.sheet := (rfl)

/-- Concatenation retains the complete original head and tail face-assignment spines. -/
theorem append_geometry (left : OwnerWalkFaces mesh walk owner)
    {lastPoint : Data.Gaussian.Basic.Canonical} {next : Walks.Walk base.bank.grid finish lastPoint}
    {nextOwner : Owner (curve.polynomial.eval finish)} (right : OwnerWalkFaces mesh next nextOwner)
    (covered : PreparedPathPrimitiveCover.PreparedClearPathModels.CoveredTracedPath walk.path owner)
    (related : Nonempty (Gaussian.Equivalence.NamedEquivalent
      (ownerName covered.traced.finishOwner) (ownerName nextOwner))) :
    HEq (left.append right covered related).geometry (PathFaces.append left.geometry right.geometry).2 := by
  unfold append
  exact cast_heq _ _

/-- The concatenated cached owner assignment reads the two original indexed words in order. -/
theorem append_geometry_indexed (left : OwnerWalkFaces mesh walk owner)
    {lastPoint : Data.Gaussian.Basic.Canonical} {next : Walks.Walk base.bank.grid finish lastPoint}
    {nextOwner : Owner (curve.polynomial.eval finish)} (right : OwnerWalkFaces mesh next nextOwner)
    (covered : PreparedPathPrimitiveCover.PreparedClearPathModels.CoveredTracedPath walk.path owner)
    (related : Nonempty (Gaussian.Equivalence.NamedEquivalent
      (ownerName covered.traced.finishOwner) (ownerName nextOwner))) :
    (left.append right covered related).geometry.indexed = left.geometry.indexed ++ right.geometry.indexed :=
  let joined := PathFaces.append left.geometry right.geometry
  let same := joined.1.property.trans (Walks.Walk.path_append walk next).symm
  (PathFaces.indexed_transport same joined.2).trans (PathFaces.indexed_append left.geometry right.geometry)

/-- The shared analytic bank consumes the supplied actual parent caches. In particular selecting a surface face does not
acquire a replacement root. -/
def comparisons (faces : OwnerWalkFaces
  mesh walk owner) (pieces : PreparedPath.CoveredSegments prepared)
    (domains : FaceDomainBank frames base.faces.regulars) (differential : Differential
      genus) (parentSheet : Fin 2)
    (caches : ParentCaches differential parentSheet pieces) :
    Comparisons differential parentSheet (faces.assign pieces) :=
  Comparisons.build domains differential parentSheet (faces.assign pieces) caches (faces.ownersAligned pieces)

/-- Every local comparison uses exactly the supplied shared finite face-domain bank. -/
theorem comparisons_shared (faces :
  OwnerWalkFaces mesh walk owner)
  (pieces : PreparedPath.CoveredSegments prepared)
    (domains : FaceDomainBank frames base.faces.regulars) (differential : Differential
      genus) (parentSheet : Fin 2)
    (caches : ParentCaches differential parentSheet pieces) :
    Comparisons.UsesDomains domains differential parentSheet (faces.assign pieces)
      (faces.comparisons pieces domains differential parentSheet caches) :=
  Comparisons.build_usesDomains domains differential parentSheet (faces.assign pieces) caches (faces.ownersAligned
    pieces)

/-- The local comparison bank retains the complete supplied original parent caches, including their covers. -/
theorem comparisons_parentCaches (faces : OwnerWalkFaces mesh walk owner)
    (pieces : PreparedPath.CoveredSegments prepared) (domains : FaceDomainBank frames base.faces.regulars)
    (differential : Differential genus) (parentSheet : Fin 2)
    (caches : ParentCaches differential parentSheet pieces) :
    Comparisons.parentCaches differential parentSheet (faces.assign pieces)
      (faces.comparisons pieces domains differential parentSheet caches) = caches :=
  Comparisons.parentCaches_build domains differential parentSheet (faces.assign pieces) caches
    (faces.ownersAligned pieces)

/-- The local comparisons retain the exact ordered parent list of the supplied original caches. -/
theorem comparisons_parents (faces :
  OwnerWalkFaces mesh walk owner)
  (pieces : PreparedPath.CoveredSegments prepared)
    (domains : FaceDomainBank frames base.faces.regulars) (differential : Differential
      genus) (parentSheet : Fin 2)
    (caches : ParentCaches differential parentSheet pieces) :
    Comparisons.parents differential parentSheet (faces.assign pieces)
      (faces.comparisons pieces domains differential parentSheet caches) = ParentCaches.parents caches :=
  (Comparisons.parents_eq differential parentSheet (faces.assign pieces) _).trans
    (ParentCaches.parents_eq caches).symm

end OwnerWalkFaces
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourFaces.FramedPuncturedGrid

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourFaces.StandardTours

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Readings.PreparedBoundaryClosure (ClosedBoundaryDoublePath)
open Purelib.Curves.Hyperelliptic.Integration.PreparedOwnerClosedBridges (OwnerClosedCyclePair)
open Purelib.Topology.Polygon.Stokes (OrientedEdge triangleEdgeOccurrences)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Roots.OwnerTraceReadings (ownerName)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid.Grid (ContainsTourVertices)
open FramedPuncturedGrid (OwnerWalkFaces)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree}
  {base : Meshes.FramedPuncturedGrid curve
    (BranchConfiguration.configurationOfData curve branches).branches higher}

/-- The return check preserves both supplied winding-one boundaries. -/
private theorem total_boundaryWindings {genus : Nat} {curve : HyperellipticCurve genus}
    {leftAmbient rightAmbient connectorAmbient : Rational.Box}
    (leftState : WindingOne.Basic.WindingOneState curve.polynomial leftAmbient)
    (rightState : WindingOne.Basic.WindingOneState curve.polynomial rightAmbient)
    (connector : Polynomial.Geometry.ClearPath curve.polynomial connectorAmbient leftState.box.anchor
      rightState.box.anchor)
    (within : connector.WithinAmbient)
    (owner : PreparedSheetContinuation.Owner (curve.polynomial.eval leftState.box.anchor)) :
    ClearPath.rawWinding
      (ClosedBoundaryDoublePath.total leftState rightState connector
        within owner).joined.data.rightBoundaryPath = 4 ∧
      ClearPath.rawWinding
      (ClosedBoundaryDoublePath.total leftState rightState connector
        within owner).joined.data.leftBoundaryPath = 4 := by
  unfold ClosedBoundaryDoublePath.total
  dsimp only
  split
  · rename_i closed accepted
    rw [ClosedBoundaryDoublePath.checkReturn_joined _ closed accepted]
    exact ⟨BranchCutLifts.ownerBoundaryPath_rawWinding rightState,
      BranchCutLifts.ownerBoundaryPath_rawWinding leftState⟩
  · exact ⟨BranchCutLifts.ownerBoundaryPath_rawWinding rightState,
      BranchCutLifts.ownerBoundaryPath_rawWinding leftState⟩

/-- Each retained A boundary changes sheets once, independently of the chosen bank depths and the root-return proof. -/
theorem aTourOfData_boundaryWindings {genus : Nat} (curve : HyperellipticCurve genus)
    (branches : BranchIsolation.Data curve) (index : Fin genus) :
    ClearPath.rawWinding
      (OwnerClosedCyclePair.ofData curve branches index).aTour.joined.data.rightBoundaryPath = 4 ∧
      ClearPath.rawWinding
      (OwnerClosedCyclePair.ofData curve branches index).aTour.joined.data.leftBoundaryPath = 4 :=
  StandardTours.total_boundaryWindings _ _ _ _ _

/-- Both retained B boundaries have their original separate winding. -/
theorem bTourOfData_boundaryWindings {genus : Nat} (curve : HyperellipticCurve genus)
    (branches : BranchIsolation.Data curve) (index : Fin genus) :
    ClearPath.rawWinding
      (OwnerClosedCyclePair.ofData curve branches index).bTour.joined.data.rightBoundaryPath = 4 ∧
      ClearPath.rawWinding
      (OwnerClosedCyclePair.ofData curve branches index).bTour.joined.data.leftBoundaryPath = 4 :=
  StandardTours.total_boundaryWindings _ _ _ _ _

/-- Every actual vertex of the retained A tour lies in the framed grid. -/
theorem aOnGrid (base : Meshes.FramedPuncturedGrid curve (BranchConfiguration.configurationOfData curve
  branches).branches higher)
    (index : Fin genus) : ContainsTourVertices base.bank.grid (OwnerClosedCyclePair.ofData curve branches
      index).aTour :=
  base.bank.baseIncluded.tour _ (BranchGrid.branchGrid_aTour curve branches higher index)

/-- Every actual vertex of the retained B tour lies in the framed grid. -/
theorem bOnGrid (base : Meshes.FramedPuncturedGrid curve (BranchConfiguration.configurationOfData curve
  branches).branches higher)
    (index : Fin genus) : ContainsTourVertices base.bank.grid (OwnerClosedCyclePair.ofData curve branches
      index).bTour :=
  base.bank.baseIncluded.tour _ (BranchGrid.branchGrid_bTour curve branches higher index)

/-- Equal actual coordinates give equal retained frame-owner names at the same sheet. -/
public theorem frameNames_eq {first last : Canonical} (frames :
    RootFrames
  base.bank.grid)
    (equal : first = last) (firstMember : ContainsVertex base.bank.grid first)
    (lastMember : ContainsVertex base.bank.grid last) (sheet : Fin 2) :
    OwnerTraceReadings.ownerName ((frames.frameAt first firstMember).owners sheet) = OwnerTraceReadings.ownerName
      ((frames.frameAt last lastMember).owners sheet) := by
  cases equal
  rfl

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourFaces.StandardTours in
/-- Grid-vertex containment, cached split walk and face assignments for one retained tour of `Pair`. -/
structure PairTour (lifted : LiftedPuncturedGrid base) (tour : ClosedBoundaryDoublePath curve) where
  /-- Every actual vertex of the retained tour lies in the framed grid. -/
  onGrid : ContainsTourVertices base.bank.grid tour
  /-- The cached split tour on the actual retained grid. -/
  walk : Walks.Walk base.bank.grid tour.joined.data.leftState.box.anchor tour.joined.data.leftState.box.anchor
  /-- The walk is exactly the split of its retained original source tour. -/
  walk_eq : walk = Grid.splitTour base.bank.grid tour onGrid
  /-- The actual retained walk face assignments and original incoming owner. -/
  faces : OwnerWalkFaces lifted.mesh walk tour.joined.data.forwardOwner

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourFaces.StandardTours in
/-- One retained source pair, both split walks, and their actual face assignments. Reading A and B never prepares their
source tours again. -/
structure Pair (lifted : LiftedPuncturedGrid base) (index : Fin genus) where
  /-- The cached original owner-closed A/B source-tour pair. -/
  source : OwnerClosedCyclePair curve
  /-- The retained source is exactly the canonical pair for this original curve, branch data and index. -/
  source_eq : source = OwnerClosedCyclePair.ofData curve branches index
  /-- Retained grid-containment, split walk and face assignments for the A tour. -/
  a : PairTour lifted source.aTour
  /-- Retained grid-containment, split walk and face assignments for the B tour. -/
  b : PairTour lifted source.bTour
  /-- Both retained tours use the same materialized starting-sheet selection. -/
  sheets_eq : a.faces.sheet = b.faces.sheet

constructive_injectivity Pair

namespace Pair

variable {lifted : LiftedPuncturedGrid base} {index : Fin genus}

/-- Every actual vertex of the retained A tour lies in the framed grid. -/
theorem aOnGrid (pair : Pair lifted index) :
    ContainsTourVertices base.bank.grid pair.source.aTour :=
  pair.a.onGrid

/-- Every actual vertex of the retained B tour lies in the framed grid. -/
theorem bOnGrid (pair : Pair lifted index) :
    ContainsTourVertices base.bank.grid pair.source.bTour :=
  pair.b.onGrid

/-- The cached split A tour on the actual retained grid. -/
abbrev aWalk (pair : Pair lifted index) :
    Walks.Walk base.bank.grid pair.source.aTour.joined.data.leftState.box.anchor
      pair.source.aTour.joined.data.leftState.box.anchor :=
  pair.a.walk

/-- The cached split B tour on the actual retained grid. -/
abbrev bWalk (pair : Pair lifted index) :
    Walks.Walk base.bank.grid pair.source.bTour.joined.data.leftState.box.anchor
      pair.source.bTour.joined.data.leftState.box.anchor :=
  pair.b.walk

/-- The A walk is exactly the split of its retained original source tour. -/
theorem aWalk_eq (pair : Pair lifted index) :
    pair.aWalk = Grid.splitTour base.bank.grid pair.source.aTour pair.aOnGrid :=
  pair.a.walk_eq

/-- The B walk is exactly the split of its retained original source tour. -/
theorem bWalk_eq (pair : Pair lifted index) :
    pair.bWalk = Grid.splitTour base.bank.grid pair.source.bTour pair.bOnGrid :=
  pair.b.walk_eq

/-- The actual retained A-walk face assignments and original incoming owner. -/
abbrev aFaces (pair : Pair lifted index) :
    OwnerWalkFaces lifted.mesh pair.aWalk pair.source.aTour.joined.data.forwardOwner :=
  pair.a.faces

/-- The actual retained B-walk face assignments and original incoming owner. -/
abbrev bFaces (pair : Pair lifted index) :
    OwnerWalkFaces lifted.mesh pair.bWalk pair.source.bTour.joined.data.forwardOwner :=
  pair.b.faces

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourFaces.StandardTours in
/-- Reuse a supplied canonical source cache. Classification is performed once for the common starting root; B consumes
A's selected frame index. -/
def ofSource (lifted : LiftedPuncturedGrid base) (index : Fin genus) (source :
  OwnerClosedCyclePair curve)
    (sourceEq : source = OwnerClosedCyclePair.ofData curve branches index) :
      Pair lifted index := by
  have aOnGrid : ContainsTourVertices base.bank.grid source.aTour := sourceEq ▸
    StandardTours.aOnGrid base index
  have bOnGrid : ContainsTourVertices base.bank.grid source.bTour := sourceEq ▸
    StandardTours.bOnGrid base index
  let aWalk := Grid.splitTour base.bank.grid source.aTour aOnGrid
  let bWalk := Grid.splitTour base.bank.grid source.bTour bOnGrid
  let aFaces := OwnerWalkFaces.build lifted.mesh aWalk (ContainsPathVertices.start
    base.bank.grid _ aOnGrid.1)
    source.aTour.joined.data.forwardOwner
  let bFirst := ContainsPathVertices.start base.bank.grid _ bOnGrid.1
  have bAligned : Nonempty (Gaussian.Equivalence.NamedEquivalent
      (OwnerTraceReadings.ownerName source.bTour.joined.data.forwardOwner)
      (OwnerTraceReadings.ownerName ((lifted.frames.frameAt _ bFirst).owners aFaces.sheet))) := by
    rw [source.bRoot_eq, ← source.aRoot_eq, ←
      StandardTours.frameNames_eq lifted.frames
      source.base_eq aFaces.first bFirst aFaces.sheet]
    exact aFaces.aligned
  let bFaces := OwnerWalkFaces.ofSheet lifted.mesh bWalk bFirst aFaces.sheet bAligned
  let aPair : PairTour lifted source.aTour := ⟨aOnGrid, aWalk, rfl, aFaces⟩
  let bPair : PairTour lifted source.bTour := ⟨bOnGrid, bWalk, rfl, bFaces⟩
  have aSheet : aPair.faces.sheet = aFaces.sheet := rfl
  have bSheet : bPair.faces.sheet = bFaces.sheet := rfl
  have sameSheet : aFaces.sheet = bFaces.sheet := rfl
  exact ⟨source, sourceEq, aPair, bPair, (aSheet.trans sameSheet).trans bSheet.symm⟩

/-- Cache the canonical owner-closed A/B source pair and its actual grid walks and face assignments. -/
def build (lifted : LiftedPuncturedGrid base) (index : Fin genus) :
  Pair lifted index :=
  Pair.ofSource lifted index
    (OwnerClosedCyclePair.ofData curve branches index) rfl

/-- The actual split A walk has raw winding eight. -/
theorem aWalk_winding (pair : Pair lifted
  index) : ClearPath.rawWinding pair.aWalk.path = 8 := by
  rw [pair.aWalk_eq, Grid.splitTour_winding, pair.source_eq]
  simpa only [BranchGridPaths.aTourWalkOfData, Grid.splitTour_winding] using
    BranchGridPaths.aTourWalkOfData_winding curve branches higher index

/-- The actual split B walk has raw winding eight. -/
theorem bWalk_winding (pair : Pair lifted
  index) : ClearPath.rawWinding pair.bWalk.path = 8 := by
  rw [pair.bWalk_eq, Grid.splitTour_winding, pair.source_eq]
  simpa only [BranchGridPaths.bTourWalkOfData, Grid.splitTour_winding] using
    BranchGridPaths.bTourWalkOfData_winding curve branches higher index

/-- The actual indexed A word closes on its original selected lifted vertex. -/
theorem a_closed (pair : Pair lifted index) :
    PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish pair.aFaces.geometry.indexed
      (lifted.vertices.index _ pair.aFaces.first pair.aFaces.sheet) (lifted.vertices.index _ pair.aFaces.first
        pair.aFaces.sheet) :=
  pair.aFaces.closed 1 pair.aWalk_winding

/-- The actual indexed B word closes on its original selected lifted vertex. -/
theorem b_closed (pair : Pair lifted index) :
    PathBoundary.PathEndpoints OrientedEdge.start OrientedEdge.finish pair.bFaces.geometry.indexed
      (lifted.vertices.index _ pair.bFaces.first pair.bFaces.sheet) (lifted.vertices.index _ pair.bFaces.first
        pair.bFaces.sheet) :=
  pair.bFaces.closed 1 pair.bWalk_winding

/-- Equal actual coordinates give equal retained vertex indices at the same sheet. -/
private theorem vertexIndex_eq {first last : Canonical} (vertices : LiftedVertices.VertexBank
  base.bank.grid)
    (equal : first = last) (firstMember : ContainsVertex base.bank.grid first)
    (lastMember : ContainsVertex base.bank.grid last) (sheet : Fin 2) :
    vertices.index first firstMember sheet = vertices.index last lastMember sheet := by cases equal; rfl

/-- The retained indexed A and B words share the same actual lifted starting vertex. -/
theorem common_base (pair : Pair lifted
  index) :
    lifted.vertices.index _ pair.aFaces.first pair.aFaces.sheet = lifted.vertices.index _ pair.bFaces.first
      pair.bFaces.sheet := by
  rw [pair.sheets_eq]
  exact Pair.vertexIndex_eq lifted.vertices
    pair.source.base_eq pair.aFaces.first pair.bFaces.first pair.bFaces.sheet

end Pair

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Standard.TourFaces.StandardTours
