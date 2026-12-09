module

public import Purelib.Topology.Surface.Sewing.SewingForest.Extend
public import Purelib.Topology.Surface.Sewing.Reindex
import Purelib.Topology.Surface.Cut.Connectivity
import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.Fin

/-! A saved complete first block enters its first extension as one actual
patch. Only the added second-block triangles enter the original remaining
seam search; original dual routes are used solely in ordinary proofs. -/

public section

namespace Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest

open Purelib.Data.List
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {vertexCount faceCount : Nat}
  {faces : Fin faceCount → Stokes.OrientedTriangle vertexCount}

/-- Select the same cached sole forest patch using ordinary existential original dual routes.

A finite product of the actual route witnesses exists constructively by
induction on their Fin bound. That existence is used only in the original
remaining-patches proof. The output is the same cached forest head; no
executable path bank, forest, seam search or sewing replay is produced.
-/
def singlePolygon_of_paths (forest : Purelib.Topology.Surface.Sewing.SewingForest faces)
    (unique : (Stokes.triangleEdgeOccurrences faces).Nodup) (root : Fin faceCount)
    (paths : ∀ index, Nonempty (DualWalks.DualWalk faces root index)) : SinglePolygon forest := by
  have connectionExists : Nonempty (DualWalks.DualConnection faces) := by
    have assemble : ∀ count (family : Fin count → Type), (∀ index, Nonempty (family index)) →
        Nonempty ((index : Fin count) → family index) := by
      intro count
      induction count with
      | zero =>
          intro family _witnesses
          exact ⟨fun index => Fin.elim0 index⟩
      | succ count ih =>
          intro family witnesses
          obtain ⟨head⟩ := witnesses 0
          obtain ⟨tail⟩ := ih (fun index => family index.succ) (fun index => witnesses index.succ)
          exact ⟨Fin.cases head tail⟩
    obtain ⟨routes⟩ := assemble faceCount (fun index => DualWalks.DualWalk faces root index) paths
    exact ⟨⟨root, routes⟩⟩
  have allUnique := Permutation.nodup (Permutation.symm (originalEdges_coverage forest)) unique
  cases equation : forest.patches with
  | nil =>
      have member := face_mem forest root
      rw [equation] at member
      exact (List.not_mem_nil member).elim
  | cons head remaining =>
      have covers : ∀ index : Fin faceCount,
          index ∈ head.faceIndices ++ remaining.flatMap SewingTree.SewnPatch.faceIndices := by
        intro index
        have member := face_mem forest index
        rw [equation] at member
        exact member
      rw [equation] at allUnique
      have maximal := forest.maximal
      rw [equation] at maximal
      have empty : remaining = [] := by
        obtain ⟨connection⟩ := connectionExists
        exact remaining_nil head remaining covers allUnique (List.pairwise_cons.mp maximal).1 connection
      exact ⟨head, equation.trans (congrArg (List.cons head) empty)⟩

end Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest

namespace Purelib.Topology.Surface.Sewing.SewingForest

open Purelib.Data.Fin (addCases_split)
open Purelib.Data.List
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {vertexCount firstCount lastCount : Nat}
  {firstFaces : Fin firstCount → OrientedTriangle vertexCount}

/-- Reindexing a complete first patch gives exactly the first block of the target face family. -/
theorem reindex_block_coverage (target : Fin (firstCount + lastCount) → OrientedTriangle vertexCount)
    (patch : SewnPatch firstFaces)
    (coverage : List.Perm patch.faceIndices (List.ofFn fun index : Fin firstCount => index))
    (reading : ∀ index, target (Fin.castAdd lastCount index) = firstFaces index) :
    List.Perm (patch.reindex target (Fin.castAdd lastCount) reading).faceIndices
      (List.ofFn (Fin.castAdd lastCount)) := by
  have mapped : ∀ {left right : List (Fin firstCount)}, List.Perm left right →
      List.Perm (left.map (Fin.castAdd lastCount)) (right.map (Fin.castAdd lastCount)) := by
    intro left right ordering
    induction ordering with
    | nil => exact .nil
    | cons index rest ih => exact .cons (Fin.castAdd lastCount index) ih
    | swap first last rest => exact .swap _ _ _
    | trans first last ihFirst ihLast => exact ihFirst.trans ihLast
  exact (List.Perm.of_eq (patch.reindex_faceIndices target (Fin.castAdd lastCount) reading)).trans
    ((mapped coverage).trans (List.Perm.of_eq OfFn.Basic.map_ofFn))

/-- Same-block routes and one actual shared side connect the saved first assembly to the original second face bank.

The first root is its original first face. Every seam witness is extracted
only inside Prop, so no face owner, path bank or original patch is rebuilt.
-/
theorem paths_of_blocks (lastFaces : Fin lastCount → OrientedTriangle vertexCount)
    (target : Fin (firstCount + lastCount) → OrientedTriangle vertexCount) (patch : SewnPatch firstFaces)
    (coverage : List.Perm patch.faceIndices (List.ofFn fun index : Fin firstCount => index))
    (firstRead : ∀ index, target (Fin.castAdd lastCount index) = firstFaces index)
    (lastRead : ∀ index, target (Fin.natAdd firstCount index) = lastFaces index)
    (lastPaths : ∀ first last, Nonempty (DualWalk lastFaces first last))
    (edge : OrientedEdge vertexCount) (firstMember : edge ∈ patch.boundary)
    (lastMember : edge.reverse ∈ triangleEdgeOccurrences lastFaces) :
    ∀ index, Nonempty (DualWalk target
      (Fin.castAdd lastCount (SewingConnected.SewingTree.firstFace patch.tree)) index) := by
  obtain ⟨firstHost, firstOn, firstAt⟩ := Cut.Patch.CutPatch.boundary_face patch.cut edge firstMember
  obtain ⟨lastHost, side, lastEq⟩ := (triangleEdgeOccurrences_mem_iff lastFaces edge.reverse).mp lastMember
  have lastAt : edge.reverse ∈ (lastFaces lastHost).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, lastEq⟩
  have firstMapped : edge ∈ (target (Fin.castAdd lastCount firstHost)).boundary :=
    Eq.mpr (congrArg (fun triangle : OrientedTriangle vertexCount => edge ∈ triangle.boundary)
      (firstRead firstHost)) firstAt
  have lastMapped : edge.reverse ∈ (target (Fin.natAdd firstCount lastHost)).boundary :=
    Eq.mpr (congrArg (fun triangle : OrientedTriangle vertexCount => edge.reverse ∈ triangle.boundary)
      (lastRead lastHost)) lastAt
  have crossing : DualWalk target (Fin.castAdd lastCount firstHost) (Fin.natAdd firstCount lastHost) :=
    .cons edge firstMapped lastMapped (.nil _)
  have rootMember := SewingConnected.SewnPatch.firstFace_mem patch
  intro index
  rcases addCases_split index with ⟨atFirst, rfl⟩ | ⟨atLast, rfl⟩
  · have member := (Permutation.mem_iff coverage atFirst).mpr (Permutation.ofFn_mem _ atFirst)
    obtain ⟨walk⟩ := patch.assembly.paths_between _ rootMember atFirst member
    exact ⟨walk.map target (fun vertex => vertex) (Fin.castAdd lastCount) firstRead⟩
  · obtain ⟨walk⟩ := patch.assembly.paths_between _ rootMember firstHost firstOn
    obtain ⟨tail⟩ := lastPaths lastHost atLast
    exact ⟨(walk.map target (fun vertex => vertex) (Fin.castAdd lastCount) firstRead).append
      (crossing.append (tail.map target (fun vertex => vertex) (Fin.natAdd firstCount) lastRead))⟩

/-- The actual embedded first patch, first extension forest and its same sole full cut polygon.

The subtype preserves the original source patch under exact face reindexing.
The returned forest and polygon are original owners, with their complete
coverage and actual assembled cut, not replacement topology certificates.
-/
@[expose] def Attachment (target : Fin (firstCount + lastCount) → OrientedTriangle vertexCount)
    (patch : SewnPatch firstFaces)
    (reading : ∀ index, target (Fin.castAdd lastCount index) = firstFaces index) :=
  (embedded : {value : SewnPatch target // value = patch.reindex target (Fin.castAdd lastCount) reading}) ×
    (forest : {value : SewingForest target //
      ∃ coverage : List.Perm embedded.val.faceIndices (List.ofFn (Fin.castAdd lastCount)),
        value = extendBlocks target embedded.val coverage}) × SewingConnected.SewingForest.SinglePolygon forest.val

/-- Extend the same retained first patch through the second face block using the original finite seam procedure once.

Reindexing preserves the original cut data and checked assembly. The same
embedded value enters extendBlocks with complete first-block coverage;
ordinary incidence and route proofs identify its actual sole output patch.
-/
def attach (target : Fin (firstCount + lastCount) → OrientedTriangle vertexCount)
    (patch : SewnPatch firstFaces)
    (coverage : List.Perm patch.faceIndices (List.ofFn fun index : Fin firstCount => index))
    (reading : ∀ index, target (Fin.castAdd lastCount index) = firstFaces index)
    (unique : (triangleEdgeOccurrences target).Nodup) (root : Fin (firstCount + lastCount))
    (paths : ∀ index, Nonempty (DualWalk target root index)) : Attachment target patch reading :=
  let embedded := patch.reindex target (Fin.castAdd lastCount) reading
  let forest := extendBlocks target embedded (reindex_block_coverage target patch coverage reading)
  ⟨⟨embedded, rfl⟩, ⟨forest, reindex_block_coverage target patch coverage reading, rfl⟩,
    SewingConnected.SewingForest.singlePolygon_of_paths forest unique root paths⟩

/-- The first-time attachment's actual forest is the original extension of its same reindexed input patch. -/
theorem attach_forest (target : Fin (firstCount + lastCount) → OrientedTriangle vertexCount)
    (patch : SewnPatch firstFaces)
    (coverage : List.Perm patch.faceIndices (List.ofFn fun index : Fin firstCount => index))
    (reading : ∀ index, target (Fin.castAdd lastCount index) = firstFaces index)
    (unique : (triangleEdgeOccurrences target).Nodup) (root : Fin (firstCount + lastCount))
    (paths : ∀ index, Nonempty (DualWalk target root index)) :
    (attach target patch coverage reading unique root paths).2.1.val =
      extendBlocks target (patch.reindex target (Fin.castAdd lastCount) reading)
        (reindex_block_coverage target patch coverage reading) := by
  rfl

end Purelib.Topology.Surface.Sewing.SewingForest
