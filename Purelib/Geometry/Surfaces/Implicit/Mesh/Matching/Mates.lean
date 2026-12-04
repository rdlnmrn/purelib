module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Matching
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Topology.Surface.Triangulation.Link

/-! # Opposite corners determined by the original directed section edges -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionMesh

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

section Closed

variable {count faceCount : Nat} {values : Fin count → Rational}
  {source : Fin faceCount → Fin 3 → EdgeRoot values} {proposal : MeshProposal source}

/-- Every actual checked corner has an opposite corner because its surface is closed. -/
public theorem closedMate (mesh : SectionMesh proposal) (edge : Corner mesh.owner) :
    ∃ mate, mesh.manifold.incidence.mate edge = some mate := by
  let checked := mesh.manifold.incidence
  cases chosen : checked.slot edge with
  | boundary index =>
    have impossible := Eq.mp (congrArg (fun length => index.val < length) mesh.closed) index.isLt
    exact (Nat.not_lt_zero _ impossible).elim
  | interior index direction => exact ⟨_, checked.mate_of_internal edge index direction chosen⟩

/-- A directed edge occurrence differs from every other original slot at one of its ordered endpoints. -/
@[expose] public def DistinctDirectedEdge (mesh : SectionMesh proposal) (first : Fin (faceCount * 3)) : Prop :=
  ∀ last : Fin (faceCount * 3),
    (Corner.ofCode mesh.owner first).edge = (Corner.ofCode mesh.owner last).edge → first = last

/-- Decide one directed edge row against the original finite corner bank. -/
public instance (mesh : SectionMesh proposal) (first : Fin (faceCount * 3)) :
    Decidable (mesh.DistinctDirectedEdge first) := by
  unfold DistinctDirectedEdge
  exact @Nat.decidableForallFin _ _ fun _ => inferInstance

/-- Check directed endpoint uniqueness on the actual retained faces, keeping the original failed corner code. -/
public def checkDirectedEdges (mesh : SectionMesh proposal) : Check mesh.DistinctDirectedEdge :=
  Check.check mesh.DistinctDirectedEdge

/-- The checked original directed edge uniqueness identifies its complete corner. -/
public theorem directedEdges_injective (mesh : SectionMesh proposal)
    (distinct : ∀ code, mesh.DistinctDirectedEdge code) :
    Function.Injective (Corner.edge (owner := mesh.owner)) := by
  intro first last same
  have exactRow := distinct first.code last.code
  rw [Corner.ofCode_code, Corner.ofCode_code] at exactRow
  exact Corner.code_injective first last (exactRow same)

end Closed

variable {ambientCount firstCount lastCount : Nat}
  {firstValues lastValues : Fin ambientCount → Rational}
  {firstSource : Fin firstCount → Fin 3 → EdgeRoot firstValues}
  {lastSource : Fin lastCount → Fin 3 → EdgeRoot lastValues}
  {firstProposal : MeshProposal firstSource} {lastProposal : MeshProposal lastSource}

/-- Matching original keyed corners preserve actual paired incidence when the first directed edges are distinct.

The original keyed vertex bijection transports both actual edge ends.
An actual mate reverses them. Agreement still holds when the physical
roots move along their original ambient edges.
-/
public theorem keyIncidence_of_keyedCorners (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
    (faces : firstCount = lastCount) (aligned : ∀ corner, first.KeyedCorner last faces corner)
    (distinct : Function.Injective (Corner.edge (owner := first.owner))) (code : Fin (firstCount * 3)) :
    first.KeyIncidence last faces code := by
  let original := Corner.ofCode first.owner code
  let move := first.cornerAt last faces
  let returnTo := last.cornerAt first faces.symm
  let vertices := first.keyedVertices last faces aligned
  have moved (corner : Corner first.owner) : corner.edge.map vertices.val.forward = (move corner).edge := by
    have next := vertices.property corner.next
    rw [first.cornerAt_next] at next
    exact congrArg₂ Stokes.OrientedEdge.mk (vertices.property corner) next
  have back (corner : Corner last.owner) : move (returnTo corner) = corner := by
    apply Corner.ext
    · exact Fin.ext rfl
    · rfl
  obtain ⟨opposite, firstMate⟩ := first.closedMate original
  obtain ⟨other, lastMate⟩ := last.closedMate (move original)
  have firstEdge := first.manifold.incidence.mate_edge original opposite firstMate
  have lastEdge := last.manifold.incidence.mate_edge (move original) other lastMate
  have physical : opposite.edge.map vertices.val.forward = (returnTo other).edge.map vertices.val.forward := by
    calc
      _ = original.edge.reverse.map vertices.val.forward := congrArg (Stokes.OrientedEdge.map vertices.val.forward)
        firstEdge
      _ = (original.edge.map vertices.val.forward).reverse := Stokes.OrientedEdge.map_reverse _ _
      _ = (move original).edge.reverse := congrArg Stokes.OrientedEdge.reverse (moved original)
      _ = other.edge := lastEdge.symm
      _ = (move (returnTo other)).edge := congrArg Corner.edge (back other).symm
      _ = _ := (moved (returnTo other)).symm
  have sameEdge : opposite.edge = (returnTo other).edge :=
    EdgeCancellation.edge_eq_of_endpoints
      (vertices.val.forward_injective (congrArg Stokes.OrientedEdge.start physical))
      (vertices.val.forward_injective (congrArg Stokes.OrientedEdge.finish physical))
  have mates : move opposite = other := (congrArg move (distinct sameEdge)).trans (back other)
  refine ⟨aligned original, ?_⟩
  change (first.manifold.incidence.mate original).map move = last.manifold.incidence.mate (move original)
  rw [firstMate, lastMate]
  exact congrArg some mates

end Purelib.Geometry.Surfaces.Implicit.SectionMesh
