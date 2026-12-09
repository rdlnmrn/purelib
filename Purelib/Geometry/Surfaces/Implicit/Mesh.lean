module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Edge
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Surface.Triangulation.Incidence.Endpoints
public import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Check
import Purelib.Topology.Mesh.EdgeCancellation.Sorted
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-!
# Checked assembly of linear implicit mesh occurrences

An original local triangle names each corner by its sign-changing ambient
edge. A submitted shared vertex bank and indexed faces are checked against
those exact keys. The original incidence and link check then validate the
closed mesh and supply its independent Euler count.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation

variable {ambientCount faceCount : Nat} {values : Fin ambientCount → Rational}
  {source : Fin faceCount → Fin 3 → EdgeRoot values}

set_option genInjectivity false in
/-- Submit indexed faces for the original local section triangles.

The indexed vertices retain their original ambient edge keys. The checker
uses the same face order as the original triangle occurrences.
-/
public structure MeshProposal {ambientCount faceCount : Nat} {values : Fin ambientCount → Rational}
    (_source : Fin faceCount → Fin 3 → EdgeRoot values) where
  /-- The number of submitted mesh vertices. -/
  vertexCount : Nat
  /-- The original ambient edge key of each submitted vertex. -/
  keys : Fin vertexCount → EdgeRoot values
  /-- The original submitted face indices in their cyclic order. -/
  faces : Fin faceCount → Stokes.OrientedTriangle vertexCount

namespace MeshProposal

variable (proposal : MeshProposal source)

/-- Check both endpoints of the original ordered ambient edge key. -/
@[expose] public def SameKey (left right : EdgeRoot values) : Prop :=
  left.val.start = right.val.start ∧ left.val.finish = right.val.finish

/-- The original endpoint pair has decidable equality. -/
instance (left right : EdgeRoot values) : Decidable (SameKey left right) := by
  unfold SameKey
  infer_instance

/-- Equal original endpoint keys identify the same certified edge root. -/
public theorem sameKey_eq {left right : EdgeRoot values} (same : SameKey left right) : left = right :=
  Subtype.ext (EdgeCancellation.edge_eq_of_endpoints same.1 same.2)

/-- Each pair of different submitted vertex indices has different original edge keys. -/
@[expose] public def Separates (first last : Fin proposal.vertexCount) : Prop :=
  SameKey (proposal.keys first) (proposal.keys last) → first = last

/-- Decide key separation by comparing the two original endpoints and submitted index. -/
instance (first last : Fin proposal.vertexCount) : Decidable (proposal.Separates first last) := by
  unfold Separates
  infer_instance

/-- This submitted corner reads the original source triangle corner key. -/
@[expose] public def Matches (face : Fin faceCount) (position : Fin 3) : Prop :=
  SameKey (proposal.keys (SewnPrimitiveFaces.corner (proposal.faces face) position)) (source face position)

/-- Decide an original corner match by comparing its two ambient endpoints. -/
instance (face : Fin faceCount) (position : Fin 3) : Decidable (proposal.Matches face position) := by
  unfold Matches
  infer_instance

end MeshProposal

set_option genInjectivity false in
/-- The checked closed mesh assembled from the submitted original edge keys. -/
public structure SectionMesh (proposal : MeshProposal source) where
  /-- The original oriented triangulation built from the submitted face bank. -/
  owner : Stokes.Triangulation proposal.vertexCount faceCount
  /-- Each original oriented face is the corresponding submitted face. -/
  owner_face : ∀ face, owner.faces face = proposal.faces face
  /-- All original mesh edges are paired. -/
  closed : owner.boundary.length = 0
  /-- Different actual vertex labels have different original ambient edge keys. -/
  separateKeys : ∀ first last, proposal.Separates first last
  /-- The original corner key agrees at each actual triangle occurrence. -/
  matchCorners : ∀ face position, proposal.Matches face position
  /-- The original directed gluing derived by the incidence checker. -/
  gluing : Gluing owner
  /-- The checked original link order at each retained vertex. -/
  orders : VectorData (LinkOrder owner) proposal.vertexCount
  /-- The actual incidence and vertex link certificates of that same triangulation. -/
  manifold : Manifold gluing orders

namespace SectionMesh

variable {proposal : MeshProposal source}

/-- Read the Euler characteristic from the actual retained occurrence counts. -/
public def euler (mesh : SectionMesh proposal) : Int := mesh.owner.eulerCharacteristic

/-- The section mesh counts its own original triangle, edge and vertex incidences. -/
public theorem euler_eq_owner (mesh : SectionMesh proposal) : mesh.euler = mesh.owner.eulerCharacteristic := (rfl)

/-- A bounded original corner reads one of the retained original ambient edge keys. -/
public theorem corner_key (mesh : SectionMesh proposal) (corner : Corner mesh.owner) :
    MeshProposal.SameKey (proposal.keys corner.vertex) (source corner.face corner.position) := by
  change MeshProposal.SameKey
    (proposal.keys (SewnPrimitiveFaces.corner (mesh.owner.faces corner.face) corner.position)) _
  rewrite [mesh.owner_face]
  exact mesh.matchCorners corner.face corner.position

/-- The two original corners with equal ambient keys read the same rational crossing position. -/
public theorem corner_position (mesh : SectionMesh proposal)
    (positions : Fin ambientCount → Vector3 Rational) (corner : Corner mesh.owner) :
    (proposal.keys corner.vertex).position positions = (source corner.face corner.position).position positions :=
  congrArg (fun edge => edge.position positions) (MeshProposal.sameKey_eq (mesh.corner_key corner))

/-- Two original corner occurrences sharing an ambient edge use the same indexed mesh vertex. -/
public theorem vertex_of_equal_keys (mesh : SectionMesh proposal) (first last : Corner mesh.owner)
    (same : MeshProposal.SameKey (source first.face first.position) (source last.face last.position)) :
    first.vertex = last.vertex := by
  have initial := mesh.corner_key first
  have terminal := mesh.corner_key last
  exact mesh.separateKeys _ _
    ⟨initial.1.trans (same.1.trans terminal.1.symm), initial.2.trans (same.2.trans terminal.2.symm)⟩

/-- Locate an actual source corner for every vertex included in the Euler count. -/
public def locateKey (mesh : SectionMesh proposal) (vertex : Fin proposal.vertexCount) :
    { corner : Corner mesh.owner //
      MeshProposal.SameKey (proposal.keys vertex) (source corner.face corner.position) } := by
  let incident := mesh.manifold.firstCorner vertex
  let retained := incident.val
  let reads := fun index =>
    MeshProposal.SameKey (proposal.keys index) (source retained.face retained.position)
  exact ⟨retained, Eq.mp (congrArg reads incident.property) (mesh.corner_key retained)⟩

end SectionMesh

namespace MeshProposal

set_option genInjectivity false in
/-- Assemble the original submitted indexed surface or retain its actual failed check. -/
public inductive Preparation (proposal : MeshProposal source) where
  /-- Two different submitted vertex indices use the same original ambient edge. -/
  | duplicate (first last : Fin proposal.vertexCount) (failure : ¬ proposal.Separates first last)
  /-- A submitted oriented corner does not read its original local section key. -/
  | corner (face : Fin faceCount) (position : Fin 3) (failure : ¬ proposal.Matches face position)
  /-- The actual generated edge cancellation has an unpaired occurrence. -/
  | boundary (owner : Stokes.Triangulation proposal.vertexCount faceCount)
      (faces : ∀ face, owner.faces face = proposal.faces face) (failure : owner.boundary.length ≠ 0)
  /-- One retained generated face repeats its submitted vertex index. -/
  | repeatedFace (owner : Stokes.Triangulation proposal.vertexCount faceCount)
      (faces : ∀ face, owner.faces face = proposal.faces face)
      (face : Fin faceCount) (failure : ¬ Gluing.DistinctFace owner face)
  /-- The original generated incidence or vertex links failed validation. -/
  | topology (owner : Stokes.Triangulation proposal.vertexCount faceCount)
      (faces : ∀ face, owner.faces face = proposal.faces face)
      (gluing : Gluing owner) (orders : VectorData (LinkOrder owner) proposal.vertexCount)
      (result : Manifold.Preparation gluing orders) (failure : ¬ result.Accepted)
  /-- The original keyed surface is checked and closed. -/
  | ready (mesh : SectionMesh proposal)

namespace Preparation

/-- Read the original certified closed mesh when the assembly actually succeeded. -/
public def readyMesh? (attempt : Preparation proposal) : Option (SectionMesh proposal) :=
  match attempt with
  | .ready mesh => some mesh
  | _ => none

/-- Finding a ready mesh identifies the complete original assembly outcome. -/
public theorem readyMesh_eq (attempt : Preparation proposal) (mesh : SectionMesh proposal)
    (same : attempt.readyMesh? = some mesh) : attempt = .ready mesh := by
  cases attempt
  case ready original =>
    change some original = some mesh at same
    cases same
    rfl
  all_goals cases same

end Preparation

/-- Assemble and check the original triangulation from its already certified key bank.

The supplied evidence concerns the exact submitted proposal. Incidence,
closedness, and vertex links are checked on the original oriented face bank.
-/
public def prepareWithKeys (proposal : MeshProposal source)
    (distinct : ∀ first last, proposal.Separates first last)
    (aligned : ∀ face position, proposal.Matches face position) : Preparation proposal :=
  let owner := EdgeCancellation.Sorted.triangulateFacesSorted proposal.faces
  let read := EdgeCancellation.Sorted.triangulateFacesSorted_faces proposal.faces
  if closed : owner.boundary.length = 0 then
    match Manifold.prepareTriangulation owner with
    | .repeatedFace face failure => .repeatedFace owner read face failure
    | .links gluing _ orders _ (.surface manifold) =>
      .ready ⟨owner, read, closed, distinct, aligned, gluing, orders, manifold⟩
    | .links gluing _ orders _ (.incidence result rejected) =>
      .topology owner read gluing orders
        (.incidence result rejected) (fun accepted => accepted)
    | .links gluing _ orders _ (.link checked vertex result rejected) =>
      .topology owner read gluing orders
        (.link checked vertex result rejected) (fun accepted => accepted)
  else .boundary owner read closed

/-- Check the exact key bank and original face indices, then validate the actual closed triangulation. -/
public def prepare (proposal : MeshProposal source) : Preparation proposal :=
  match Check.check (fun first => ∀ last, proposal.Separates first last) with
  | .invalid first failure =>
    match Check.check (proposal.Separates first) with
    | .invalid last repeated => .duplicate first last repeated
    | .valid all => False.elim (failure all)
  | .valid distinct =>
    match Check.check (fun face => ∀ position, proposal.Matches face position) with
    | .invalid face failure =>
      match Check.check (proposal.Matches face) with
      | .invalid position wrong => .corner face position wrong
      | .valid all => False.elim (failure all)
    | .valid aligned => proposal.prepareWithKeys distinct aligned

end MeshProposal

end Purelib.Geometry.Surfaces.Implicit
