module

public import Purelib.Geometry.Surfaces.Implicit.Mesh
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Cardinality
import Purelib.Tactic.QuotientFreeOmega

/-! # Matching closed sections by original ambient edge keys -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionMesh

open Purelib.Data.Fin (Bijection Check)
open Purelib.Data.Fin.Cardinality (fin_card_le_of_injective_direct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

/-- Equal original vertex and face counts give equal Euler counts for two checked closed meshes. -/
public theorem euler_eq_of_counts {firstAmbient lastAmbient firstCount lastCount : Nat}
    {firstValues : Fin firstAmbient → Rational} {lastValues : Fin lastAmbient → Rational}
    {firstSource : Fin firstCount → Fin 3 → EdgeRoot firstValues}
    {lastSource : Fin lastCount → Fin 3 → EdgeRoot lastValues}
    {firstProposal : MeshProposal firstSource} {lastProposal : MeshProposal lastSource}
    (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
    (vertices : firstProposal.vertexCount = lastProposal.vertexCount) (faces : firstCount = lastCount) :
    first.euler = last.euler := by
  rw [first.euler_eq_owner, last.euler_eq_owner]
  have left := first.manifold.closed_vertex_face_count first.closed
  have right := last.manifold.closed_vertex_face_count last.closed
  omega0

section Corners

variable {firstAmbient lastAmbient firstCount lastCount : Nat}
  {firstValues : Fin firstAmbient → Rational} {lastValues : Fin lastAmbient → Rational}
  {firstSource : Fin firstCount → Fin 3 → EdgeRoot firstValues}
  {lastSource : Fin lastCount → Fin 3 → EdgeRoot lastValues}
  {firstProposal : MeshProposal firstSource} {lastProposal : MeshProposal lastSource}

/-- Move an original corner to the same face number and cyclic slot in the other section. -/
@[expose] public def cornerAt (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
    (faces : firstCount = lastCount) (corner : Corner first.owner) : Corner last.owner :=
  ⟨Fin.cast faces corner.face, corner.position⟩

/-- The same cyclic corner step is retained at the same original face number. -/
public theorem cornerAt_next (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
    (faces : firstCount = lastCount) (corner : Corner first.owner) :
    first.cornerAt last faces corner.next = (first.cornerAt last faces corner).next := (rfl)

end Corners

variable {ambientCount firstCount lastCount : Nat}
  {firstValues lastValues : Fin ambientCount → Rational}
  {firstSource : Fin firstCount → Fin 3 → EdgeRoot firstValues}
  {lastSource : Fin lastCount → Fin 3 → EdgeRoot lastValues}
  {firstProposal : MeshProposal firstSource} {lastProposal : MeshProposal lastSource}

/-- The actual original corner's two ambient endpoint indices agree at the same cyclic occurrence. -/
@[expose] public def KeyedCorner (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
    (faces : firstCount = lastCount) (corner : Corner first.owner) : Prop :=
  let mapped := first.cornerAt last faces corner
  (firstSource corner.face corner.position).val = (lastSource mapped.face mapped.position).val

/-- Check the exact ambient key and actual mate at the same original face occurrence.

The physical root can move on the same original edge. The equality
compares its ordered ambient endpoint indices and both meshes'
checked opposite corner occurrences.
-/
@[expose] public def KeyIncidence (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
    (faces : firstCount = lastCount) (code : Fin (firstCount * 3)) : Prop :=
  let corner := Corner.ofCode first.owner code
  let mapped := first.cornerAt last faces corner
  first.KeyedCorner last faces corner ∧
    (first.manifold.incidence.mate corner).map (first.cornerAt last faces) = last.manifold.incidence.mate mapped

/-- Decide both original key equality and the actual retained opposite-corner equality. -/
public instance (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
    (faces : firstCount = lastCount) (code : Fin (firstCount * 3)) :
    Decidable (first.KeyIncidence last faces code) := by
  unfold KeyIncidence KeyedCorner
  infer_instance

set_option genInjectivity false in
/-- Retain an exact keyed incidence comparison or its original failing face count or corner. -/
public inductive KeyIncidenceCheck (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
  /-- The actual face inventories have different lengths. -/
  | faceCount (different : firstCount ≠ lastCount)
  /-- The original corner code has a different geometric key or mate. -/
  | corner (faces : firstCount = lastCount) (code : Fin (firstCount * 3))
      (failed : ¬ first.KeyIncidence last faces code)
  /-- Every original cyclic slot has the same key and actual mate. -/
  | matched (faces : firstCount = lastCount) (aligned : ∀ code, first.KeyIncidence last faces code)

/-- Compare the actual retained incidences in their original face order. -/
public def checkKeyIncidence (first : SectionMesh firstProposal) (last : SectionMesh lastProposal) :
    KeyIncidenceCheck first last :=
  if faces : firstCount = lastCount then
    match Check.check (first.KeyIncidence last faces) with
    | .valid all => .matched faces all
    | .invalid corner failure => .corner faces corner failure
  else .faceCount faces

/-- Recover the original corner's key and actual mate alignment from the checked occurrence table. -/
public theorem keyIncidence_at (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
    (faces : firstCount = lastCount)
    (aligned : ∀ code, first.KeyIncidence last faces code) (corner : Corner first.owner) :
    let mapped := first.cornerAt last faces corner
    first.KeyedCorner last faces corner ∧
      (first.manifold.incidence.mate corner).map (first.cornerAt last faces) = last.manifold.incidence.mate mapped := by
  have retained := aligned corner.code
  unfold KeyIncidence at retained
  rw [Corner.ofCode_code] at retained
  exact retained

/-- A matching endpoint value fixes its vertex in the same checked section. -/
private theorem keyValue_injective (mesh : SectionMesh firstProposal) {first last : Fin firstProposal.vertexCount}
    (same : (firstProposal.keys first).val = (firstProposal.keys last).val) : first = last :=
  mesh.separateKeys first last ⟨congrArg Stokes.OrientedEdge.start same, congrArg Stokes.OrientedEdge.finish same⟩

/-- A displayed corner's actual vertex has the original ordered ambient endpoint value. -/
private theorem keyValue_at (mesh : SectionMesh firstProposal) (corner : Corner mesh.owner) :
    (firstProposal.keys corner.vertex).val = (firstSource corner.face corner.position).val :=
  congrArg Subtype.val (MeshProposal.sameKey_eq (mesh.corner_key corner))

/-- A matching incidence identifies original mesh vertices by their own retained ambient edge keys.

Each direction takes an actual incident original corner of the vertex.
Equal endpoint values prove inverse laws and identify the map at every
original corner, including those not chosen as a vertex's anchor.
-/
public def keyedVertices (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
    (faces : firstCount = lastCount)
    (aligned : ∀ corner, first.KeyedCorner last faces corner) :
    { vertex : Bijection firstProposal.vertexCount lastProposal.vertexCount //
      ∀ corner : Corner first.owner, vertex.forward corner.vertex = (first.cornerAt last faces corner).vertex } := by
  let forward (vertex : Fin firstProposal.vertexCount) :=
    (first.cornerAt last faces (first.locateKey vertex).val).vertex
  let backward (vertex : Fin lastProposal.vertexCount) :=
    (last.cornerAt first faces.symm (last.locateKey vertex).val).vertex
  have at_forward (corner : Corner first.owner) :
      (firstProposal.keys corner.vertex).val = (lastProposal.keys (first.cornerAt last faces corner).vertex).val :=
    (keyValue_at first corner).trans ((aligned corner).trans
      (keyValue_at last (first.cornerAt last faces corner)).symm)
  have maps_forward (vertex : Fin firstProposal.vertexCount) :
      (firstProposal.keys vertex).val = (lastProposal.keys (forward vertex)).val := by
    let anchor := first.locateKey vertex
    exact (congrArg Subtype.val (MeshProposal.sameKey_eq anchor.property)).trans
      ((aligned anchor.val).trans
        (keyValue_at last (first.cornerAt last faces anchor.val)).symm)
  have maps_backward (vertex : Fin lastProposal.vertexCount) :
      (lastProposal.keys vertex).val = (firstProposal.keys (backward vertex)).val := by
    let anchor := last.locateKey vertex
    let mapped := last.cornerAt first faces.symm anchor.val
    have back : first.cornerAt last faces mapped = anchor.val := by
      apply Corner.ext
      · apply Fin.ext
        rfl
      · rfl
    have retained := aligned mapped
    unfold KeyedCorner at retained
    rw [back] at retained
    exact (congrArg Subtype.val (MeshProposal.sameKey_eq anchor.property)).trans
      (retained.symm.trans (keyValue_at first mapped).symm)
  refine ⟨⟨forward, backward, ?_, ?_⟩, ?_⟩
  · intro vertex
    exact keyValue_injective first ((maps_backward (forward vertex)).symm.trans (maps_forward vertex).symm)
  · intro vertex
    exact keyValue_injective last ((maps_forward (backward vertex)).symm.trans (maps_backward vertex).symm)
  · intro corner
    exact keyValue_injective last ((maps_forward corner.vertex).symm.trans (at_forward corner))

/-- Matching original keyed incidences preserve the two independent closed Euler counts. -/
public theorem euler_eq_of_keyedCorners (first : SectionMesh firstProposal) (last : SectionMesh lastProposal)
    (faces : firstCount = lastCount) (aligned : ∀ corner, first.KeyedCorner last faces corner) :
    first.euler = last.euler := by
  let vertex := (first.keyedVertices last faces aligned).val
  have same := Nat.le_antisymm (fin_card_le_of_injective_direct vertex.forward vertex.forward_injective)
    (fin_card_le_of_injective_direct vertex.backward vertex.reverse.forward_injective)
  exact first.euler_eq_of_counts last same faces

end Purelib.Geometry.Surfaces.Implicit.SectionMesh
