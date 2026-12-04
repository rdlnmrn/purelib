module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionVertices
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Topology.Surface.Triangulation.Preparation

/-! # Target interface vertices of the actual original right-edge tilings -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.PairBank

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}
  {nextProposal : MeshProposal next.flat.source} {rightMesh : SectionMesh nextProposal}
  {seams : PairBank bank ready rightMesh} {resolved : ∀ pair, (seams.get pair).Resolved}

namespace Projected

/-- The exact clock tested at the indicated end of the stored projected span. -/
private abbrev endpointClock (piece : Piece seams) (last : Bool) : Rational :=
  if last then piece.store.span.finish else piece.store.span.start

/-- A normalized original piece stays inside the stored right unit clock. -/
private theorem endpointClock_bounds (piece : Piece seams) (last : Bool) :
    0 ≤ endpointClock piece last ∧ endpointClock piece last ≤ 1 := by
  have inside := piece.store.inside
  cases last
  · exact ⟨inside.1, inside.2.1.le.trans inside.2.2⟩
  · exact ⟨inside.1.trans inside.2.1.le, inside.2.2⟩

/-- Strict clocks retain exactly their original target edge index and numerical clock. -/
private theorem endpointKey_interior (piece : Piece seams) (last : Bool) {time : Rational}
    (read : endpointClock piece last = time) (lower : 0 < time) (upper : time < 1) :
    piece.endpointKey last = .inr (piece.store.edge, time) := by
  rw [piece.endpointKey_eq]
  change (if endpointClock piece last = 0 then _ else if endpointClock piece last = 1 then _ else _) = _
  rw [read, ite_eq_right lower.ne.symm, ite_eq_right upper.ne]
  exact congrArg (fun time => Sum.inr (piece.store.edge, time)) read

/-- Every named strict endpoint recovers its actual projected occurrence and unit-clock separation. -/
private theorem read_endpointKey_interior (piece : Piece seams) (last : Bool)
    {edge : Fin rightMesh.owner.internalEdges.length} {time : Rational}
    (read : piece.endpointKey last = .inr (edge, time)) :
    piece.store.edge = edge ∧ endpointClock piece last = time ∧ 0 < time ∧ time < 1 := by
  rw [piece.endpointKey_eq] at read
  change (if endpointClock piece last = 0 then _ else if endpointClock piece last = 1 then _ else _) =
    Sum.inr (edge, time) at read
  by_cases zero : endpointClock piece last = 0
  · rw [ite_eq_left zero] at read
    nomatch read
  by_cases one : endpointClock piece last = 1
  · rw [ite_eq_right zero, ite_eq_left one] at read
    nomatch read
  rw [ite_eq_right zero, ite_eq_right one] at read
  have actual := Sum.inr.inj read
  have clock : endpointClock piece last = time := congrArg Prod.snd actual
  have bounds := endpointClock_bounds piece last
  refine ⟨congrArg Prod.fst actual, clock, ?_, ?_⟩
  · rw [← clock]
    exact ⟨bounds.1, fun back => zero (Basic.le_antisymm _ _ back bounds.1)⟩
  · rw [← clock]
    exact ⟨bounds.2, fun back => one (Basic.le_antisymm _ _ bounds.2 back)⟩

/-- The same actual piece is retained in a right-edge attempt exactly when its stored edge matches. -/
private theorem mem_entries (projected : Projected seams resolved)
    {edge : Fin rightMesh.owner.internalEdges.length} (attempt : EdgeAttempt projected edge) (piece : Piece seams) :
    piece ∈ attempt.entries ↔ piece ∈ projected.val ∧ piece.store.edge = edge := by
  have fromSource := seams.mem_projectPieces resolved piece
  rw [← projected.property] at fromSource
  rw [attempt.original]
  exact (projected.mem_onEdge edge piece).trans
    ⟨fun item => ⟨fromSource.mpr item.1, item.2⟩, fun item => ⟨fromSource.mp item.1, item.2⟩⟩

section

variable (projected : Projected seams resolved)
  (attempts : ∀ edge : Fin rightMesh.owner.internalEdges.length, EdgeAttempt projected edge)
  (verified : ∀ edge, (attempts edge).Certified)

/-- The actual original right edge begins at clock zero. -/
private theorem unit_start : unitClock.start = 0 := congrArg Cell.start unitClock_eq

/-- The actual original right edge ends at clock one. -/
private theorem unit_finish : unitClock.finish = 1 := congrArg Cell.finish unitClock_eq

/-- A target edge-clock name occurs exactly at an interior split of that same certified original edge. -/
public theorem mem_targetVertexNames_interior (edge : Fin rightMesh.owner.internalEdges.length) (time : Rational) :
    Sum.inr (edge, time) ∈ projected.targetVertexNames ↔ time ∈ (verified edge).val.interiorEndpoints := by
  let tile := (verified edge).val
  constructor
  · intro member
    obtain ⟨piece, present, last, key⟩ := (projected.mem_targetVertexNames _).mp member
    obtain ⟨stored, clock, lower, upper⟩ := read_endpointKey_interior piece last key
    obtain ⟨index, actual⟩ :=
      List.mem_iff_get.mp ((mem_entries projected (attempts edge) piece).mpr ⟨present, stored⟩)
    have retained : endpointClock piece last ∈ tile.endpoints := by
      cases last
      · exact actual ▸ tile.start_mem_endpoints index
      · exact actual ▸ tile.finish_mem_endpoints index
    exact (tile.mem_interiorEndpoints time).mpr
      ⟨clock ▸ retained, unit_start.symm ▸ lower, unit_finish.symm ▸ upper⟩
  · intro member
    obtain ⟨index, clock⟩ := tile.exists_start_of_mem_interiorEndpoints member
    let piece := (attempts edge).entries.get index
    have present := (mem_entries projected (attempts edge) piece).mp (List.mem_iff_get.mpr ⟨index, rfl⟩)
    have interior := (tile.mem_interiorEndpoints time).mp member
    have name := endpointKey_interior piece false clock
      (unit_start ▸ interior.2.1) (unit_finish ▸ interior.2.2)
    exact (projected.mem_targetVertexNames _).mpr
      ⟨piece, present.1, false, name.trans (congrArg (fun edge => Sum.inr (edge, time)) present.2)⟩

include attempts verified in
/-- The certified tiling realizes both original endpoints of each stored right edge. -/
private theorem mem_terminal (edge : Fin rightMesh.owner.internalEdges.length) (last : Bool) :
    let corner := rightMesh.manifold.incidence.corner (.interior edge false)
    Sum.inl (if last then corner.next.vertex else corner.vertex) ∈ projected.targetVertexNames := by
  let tile := (verified edge).val
  let time : Rational := if last then 1 else 0
  have lower : unitClock.start ≤ time := by
    rw [unit_start]
    cases last <;> decide
  have upper : time ≤ unitClock.finish := by
    rw [unit_finish]
    cases last <;> decide
  let selected := tile.locate time lower upper
  let piece := (attempts edge).entries.get selected.val
  have ins := piece.store.inside
  have present := (mem_entries projected (attempts edge) piece).mp
    (List.mem_iff_get.mpr ⟨selected.val, rfl⟩)
  apply (projected.mem_targetVertexNames _).mpr
  refine ⟨piece, present.1, last, ?_⟩
  rw [piece.endpointKey_eq]
  cases last
  · have test : piece.store.span.start ≤ 0 := selected.property.1
    have zero := Basic.le_antisymm _ _ test ins.1
    change (if piece.store.span.start = 0 then _ else if piece.store.span.start = 1 then _ else _) = _
    rw [ite_eq_left zero, present.2]
    rfl
  · have test : 1 ≤ piece.store.span.finish := selected.property.2
    have one := Basic.le_antisymm _ _ ins.2.2 test
    change (if piece.store.span.finish = 0 then _ else if piece.store.span.finish = 1 then _ else _) = _
    rw [one, ite_eq_right (by decide : (1 : Rational) ≠ 0), ite_eq_left rfl, present.2]
    rfl

include attempts verified in
/-- Every original right vertex appears at an endpoint of one of its actual incident right edges. -/
public theorem mem_targetVertexNames_vertex (vertex : Fin nextProposal.vertexCount) :
    Sum.inl vertex ∈ projected.targetVertexNames := by
  let original := rightMesh.manifold.firstCorner vertex
  let inc := rightMesh.manifold.incidence
  cases slot : inc.slot original.val with
  | boundary absent => exact (Nat.not_lt_zero absent.val (rightMesh.closed ▸ absent.isLt)).elim
  | interior edge reversed =>
    let forward := inc.corner (.interior edge false)
    cases reversed
    · have read := (congrArg inc.corner slot).symm.trans (inc.corner_slot original.val)
      have first : forward.vertex = vertex := (congrArg Corner.vertex read).trans original.property
      exact first ▸ mem_terminal projected attempts verified edge false
    · have matched : inc.mate original.val = some forward := inc.mate_of_internal original.val edge true slot
      have last : forward.next.vertex = vertex :=
        (inc.mate_next_vertex original.val forward matched).trans original.property
      exact last ▸ mem_terminal projected attempts verified edge true

/-- The strict interior keys on one original right edge from its actual certified split parameters. -/
private def edgeKeys (edge : Fin rightMesh.owner.internalEdges.length) : List (VertexKey rightMesh) :=
  (verified edge).val.interiorEndpoints.map (fun time => .inr (edge, time))

/-- Enumerate original right vertices and strict seam split keys in original edge order. -/
public def tiledVertexNames : List (VertexKey rightMesh) :=
  (List.ofFn fun vertex : Fin nextProposal.vertexCount => Sum.inl vertex) ++
    (List.ofFn fun edge : Fin rightMesh.owner.internalEdges.length => edge).flatMap
      (edgeKeys projected attempts verified)

/-- Keys within and across distinct right edges never duplicate a strict interior vertex. -/
private theorem edgeKeys_nodup (edges : List (Fin rightMesh.owner.internalEdges.length))
    (unique : edges.Nodup) : (edges.flatMap (edgeKeys projected attempts verified)).Nodup := by
  induction edges with
  | nil => exact .nil
  | cons edge remaining retained =>
    rw [Flatten.flatMap_cons]
    have distinct := List.pairwise_cons.mp unique
    refine Nodup.nodup_append ?_ (retained distinct.2) ?_
    · exact Nodup.nodup_map_of_injective (fun _ _ same => congrArg Prod.snd (Sum.inr.inj same))
        (verified edge).val.interiorEndpoints_nodup
    · intro first firstIn last lastIn same
      obtain ⟨time, _, origin⟩ := Map.mem_map.mp firstIn
      obtain ⟨other, present, mapped⟩ := Flatten.mem_flatMap.mp lastIn
      obtain ⟨otherTime, _, otherOrigin⟩ := Map.mem_map.mp mapped
      have key : Sum.inr (edge, time) = (Sum.inr (other, otherTime) : VertexKey rightMesh) :=
        origin.trans (same.trans otherOrigin.symm)
      exact distinct.1 other present (congrArg Prod.fst (Sum.inr.inj key))

/-- Original vertex names and strict edge-clock names form a duplicate-free inventory. -/
private theorem tiledVertexNames_nodup : (tiledVertexNames projected attempts verified).Nodup := by
  unfold tiledVertexNames
  refine Nodup.nodup_append (OfFn.Nodup.nodup_ofFn_of_injective fun _ _ same => Sum.inl.inj same)
    (edgeKeys_nodup projected attempts verified _ (OfFn.Nodup.nodup_ofFn_of_injective fun _ _ same => same)) ?_
  intro first firstIn last lastIn same
  obtain ⟨vertex, original⟩ := OfFn.Basic.mem_ofFn.mp firstIn
  obtain ⟨edge, _, arrived⟩ := Flatten.mem_flatMap.mp lastIn
  obtain ⟨time, _, interior⟩ := Map.mem_map.mp arrived
  have impossible : Sum.inl vertex = (Sum.inr (edge, time) : VertexKey rightMesh) :=
    original.trans (same.trans interior.symm)
  nomatch impossible

/-- The actual deduplication and the tiled target inventory contain the same distinct original keys. -/
public theorem tiledVertexNames_perm :
    List.Perm projected.targetVertexNames (tiledVertexNames projected attempts verified) := by
  apply Permutation.of_nodup_mem_iff projected.targetVertexNames_nodup
    (tiledVertexNames_nodup projected attempts verified)
  intro key
  cases key with
  | inl vertex =>
    constructor
    · intro _
      exact Membership.mem_append.mpr (Or.inl (OfFn.Basic.mem_ofFn.mpr ⟨vertex, rfl⟩))
    · intro _
      exact mem_targetVertexNames_vertex projected attempts verified vertex
  | inr pair =>
    obtain ⟨edge, time⟩ := pair
    constructor
    · intro member
      have found := (mem_targetVertexNames_interior projected attempts verified edge time).mp member
      exact Membership.mem_append.mpr (Or.inr (Flatten.mem_flatMap.mpr
        ⟨edge, OfFn.Basic.mem_ofFn.mpr ⟨edge, rfl⟩, Map.mem_map.mpr ⟨time, found, rfl⟩⟩))
    · intro member
      rcases Membership.mem_append.mp member with original | interior
      · obtain ⟨vertex, impossible⟩ := OfFn.Basic.mem_ofFn.mp original
        nomatch impossible
      obtain ⟨other, _, found⟩ := Flatten.mem_flatMap.mp interior
      obtain ⟨otherTime, actual, same⟩ := Map.mem_map.mp found
      have key := Sum.inr.inj same
      have edge_eq : other = edge := congrArg Prod.fst key
      have time_eq : otherTime = time := congrArg Prod.snd key
      apply (mem_targetVertexNames_interior projected attempts verified edge time).mpr
      rw [← edge_eq, ← time_eq]
      exact actual

/-- The actual edge-key list length is the sum of its original interior split counts. -/
private theorem edgeKeys_length_sum (edges : List (Fin rightMesh.owner.internalEdges.length)) :
    (edges.flatMap (edgeKeys projected attempts verified)).length =
      (edges.map fun edge => (verified edge).val.interiorEndpoints.length).foldr Nat.add 0 := by
  induction edges with
  | nil => rfl
  | cons edge remaining retained =>
    rw [Flatten.flatMap_cons, Append.length_append, List.map_cons, List.foldr_cons, retained]
    unfold edgeKeys
    rw [Map.length_map]
    rfl

/-- The target endpoint inventory has every original vertex and one name per strict right-edge split. -/
public theorem targetVertexNames_length :
    projected.targetVertexNames.length =
      nextProposal.vertexCount +
        (List.ofFn fun edge => (verified edge).val.interiorEndpoints.length).foldr Nat.add 0 := by
  rw [Permutation.length_eq (tiledVertexNames_perm projected attempts verified)]
  unfold tiledVertexNames
  rw [Append.length_append, OfFn.Basic.length_ofFn, edgeKeys_length_sum projected attempts verified,
      OfFn.Basic.map_ofFn]
  rfl

end

end Projected

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.PairBank
