module

public import Purelib.Topology.Surface.Triangulation.Contraction
import Purelib.Topology.Surface.Word.Selection
import Purelib.Topology.Surface.Word.Reversal
import Purelib.Data.List.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original closed-star patches with proper contiguous-arc attachments

A patch retains distinct original vertices and actual internal cells used
for its shelling. Each new exhaustive closed star meets the old patch along
a proper contiguous original frontier arc and exactly its cached incident faces. Its
ordered outer boundary is computed by replacing that occurrence with the
new star's complementary arc. A contraction is derived from this geometric
producer; neither a desired boundary nor a contraction is an input.

Primal triangle sewing trees and cut patches retain different cell owners.
This family retains the same original dual vertex cells, original face
corners and bounded internal-edge indices throughout. It certifies the
stated finite shelling domain, without arbitrary contractibility claims.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.StarPatch

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.SignedWord (SignedGenerator)
open Purelib.Topology.Surface.Word.Vertices
open Purelib.Topology.Surface.Triangulation.Contraction
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

/-- Check original bounded vertex membership with the structural finite-index equality. -/
scoped instance (priority := 1002) vertexMembershipDecidable {size : Nat} (vertex : Fin size)
    (vertices : List (Fin size)) : Decidable (vertex ∈ vertices) :=
  @Membership.decideEq (Fin size) (instDecidableEqFin size) vertex vertices

/-- Check original oriented cell membership with the retained signed occurrence equality. -/
scoped instance (priority := 1002) signedCellMembershipDecidable {size : Nat} (cell : SignedGenerator size)
    (cells : List (SignedGenerator size)) : Decidable (cell ∈ cells) :=
  Membership.decideEq cell cells

/-- Read the original vertex on the positive-star side of the same signed dual-cell occurrence. -/
@[expose] def inner (surface : Manifold gluing orders) (letter : SignedGenerator owner.internalEdges.length) :
    Fin vertexCount := surface.incidence.cellVertex letter.index (!letter.reversed)

/-- Read the original vertex on the opposite side of the same retained signed dual-cell occurrence. -/
@[expose] def outer (surface : Manifold gluing orders) (letter : SignedGenerator owner.internalEdges.length) :
    Fin vertexCount := surface.incidence.cellVertex letter.index letter.reversed

/-- Reversing an original signed dual occurrence interchanges its two same original vertex cells. -/
theorem inner_inverse (surface : Manifold gluing orders) (letter : SignedGenerator owner.internalEdges.length) :
    inner surface letter.inverse = outer surface letter := by
  cases letter with
  | mk index reversed => cases reversed <;> rfl

/-- Reversing an original signed dual occurrence reads its original positive-star vertex on the opposite side. -/
theorem outer_inverse (surface : Manifold gluing orders) (letter : SignedGenerator owner.internalEdges.length) :
    outer surface letter.inverse = inner surface letter := rfl

/-- The two original vertex cells adjacent to an actual signed dual occurrence are distinct. -/
theorem inner_ne_outer (surface : Manifold gluing orders) (letter : SignedGenerator owner.internalEdges.length) :
    inner surface letter ≠ outer surface letter := by
  cases letter with
  | mk index reversed => cases reversed <;> exact surface.incidence.cellVertex_ne index _

/-- An original signed cell lies on the selected region's oriented frontier exactly when it separates its two sides. -/
@[expose] def Frontier (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (letter : SignedGenerator owner.internalEdges.length) : Prop :=
  inner surface letter ∈ vertices ∧ outer surface letter ∉ vertices

/-- Original face contact reads one of the same three actual bounded corner positions. -/
@[expose] def Touches (vertices : List (Fin vertexCount)) (face : Fin faceCount) : Prop :=
  ∃ position : Fin 3, (Corner.mk face position : Corner owner).vertex ∈ vertices

/-- Original finite face contact has executable decidability through its three retained corner positions. -/
instance touchesDecidable (vertices : List (Fin vertexCount)) (face : Fin faceCount) :
    Decidable (Touches (owner := owner) vertices face) :=
  if first : (Corner.mk face 0 : Corner owner).vertex ∈ vertices then .isTrue ⟨0, first⟩
  else if second : (Corner.mk face 1 : Corner owner).vertex ∈ vertices then .isTrue ⟨1, second⟩
  else if third : (Corner.mk face 2 : Corner owner).vertex ∈ vertices then .isTrue ⟨2, third⟩
  else .isFalse (fun contact => by
    obtain ⟨position, member⟩ := contact
    rcases Corner.cyclic_positions 0 position with same | same | same
    · cases same; exact first member
    · cases same; exact second member
    · cases same; exact third member)

/-- No other original internal cell joins the new original vertex to the selected old vertex region. -/
@[expose] def CellContact (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (cell : Fin owner.internalEdges.length) (side : Bool) : Prop :=
  ∀ other : Fin owner.internalEdges.length, ∀ reversed : Bool,
    inner surface ⟨other, reversed⟩ = surface.incidence.cellVertex cell (!side) →
      outer surface ⟨other, reversed⟩ ∈ vertices → other = cell

/-- The new original star meets the old region only at the same selected cell's two original cached face parents. -/
@[expose] def FaceContact (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (cell : Fin owner.internalEdges.length) (side : Bool) : Prop :=
  ∀ face : Fin faceCount, Touches (owner := owner) [surface.incidence.cellVertex cell (!side)] face →
    Touches (owner := owner) vertices face →
      face = (surface.incidence.corner (.interior cell side)).face ∨
        face = (surface.incidence.corner (.interior cell (!side))).face

/-- Decide the complete original bounded-cell contact condition without identifying coincident endpoint pairs. -/
instance cellContactDecidable (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (cell : Fin owner.internalEdges.length) (side : Bool) : Decidable (CellContact surface vertices cell side) :=
  inferInstanceAs (Decidable (∀ other : Fin owner.internalEdges.length, ∀ reversed : Bool,
    inner surface ⟨other, reversed⟩ = surface.incidence.cellVertex cell (!side) →
      outer surface ⟨other, reversed⟩ ∈ vertices → other = cell))

/-- Decide original face intersection using only the same bounded face and corner banks. -/
instance faceContactDecidable (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (cell : Fin owner.internalEdges.length) (side : Bool) : Decidable (FaceContact surface vertices cell side) :=
  inferInstanceAs (Decidable (∀ face : Fin faceCount,
    Touches (owner := owner) [surface.incidence.cellVertex cell (!side)] face →
      Touches (owner := owner) vertices face →
        face = (surface.incidence.corner (.interior cell side)).face ∨
          face = (surface.incidence.corner (.interior cell (!side))).face))

set_option genInjectivity false in
/-- Exact original cell and face conditions for attaching a fresh closed star along one proper frontier cell.

The conditions concern only the selected original vertex region, original
cell slots and actual face-corner incidences. They contain no boundary word,
contraction, metric, matrix or winding premise.
-/
structure Attachment (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (cell : Fin owner.internalEdges.length) (side : Bool) : Prop where
  /-- The selected cell's old original endpoint belongs to the same existing region. -/
  inside : surface.incidence.cellVertex cell side ∈ vertices
  /-- Its opposite original endpoint is a fresh original vertex cell. -/
  fresh : surface.incidence.cellVertex cell (!side) ∉ vertices
  /-- The fresh original vertex has its same exhaustive closed original link. -/
  closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true
  /-- No other original cell is attached between the new star and the old region. -/
  cells : CellContact surface vertices cell side
  /-- No other original face parent identifies the new star with the old region. -/
  faces : FaceContact surface vertices cell side

/-- Check each finite original attachment condition using executable original index and corner decisions. -/
instance attachmentDecidable (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (cell : Fin owner.internalEdges.length) (side : Bool) : Decidable (Attachment surface vertices cell side) :=
  if inside : surface.incidence.cellVertex cell side ∈ vertices then
    if fresh : surface.incidence.cellVertex cell (!side) ∉ vertices then
      if closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true then
        if cells : CellContact surface vertices cell side then
          if faces : FaceContact surface vertices cell side then .isTrue ⟨inside, fresh, closed, cells, faces⟩
          else .isFalse (fun checked => faces checked.faces)
        else .isFalse (fun checked => cells checked.cells)
      else .isFalse (fun checked => closed checked.closed)
    else .isFalse (fun checked => fresh checked.fresh)
  else .isFalse (fun checked => inside checked.inside)

/-- The selected original frontier letter is oriented positively around the old retained vertex region. -/
@[expose] def shared (cell : Fin owner.internalEdges.length) (side : Bool) :
    SignedGenerator owner.internalEdges.length := ⟨cell, !side⟩

/-- The selected shared-cell orientation has the old original vertex on its positive-star side. -/
theorem shared_inner (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool) :
    inner surface (shared cell side) = surface.incidence.cellVertex cell side := by
  cases side <;> rfl

/-- The selected shared-cell orientation has the fresh original vertex on its opposite side. -/
theorem shared_outer (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool) :
    outer surface (shared cell side) = surface.incidence.cellVertex cell (!side) := rfl

/-- Each actual shared cell certified for attachment is on the selected region's exact oriented frontier. -/
theorem Attachment.frontier {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {cell : Fin owner.internalEdges.length} {side : Bool} (checked : Attachment surface vertices cell side) :
    Frontier surface vertices (shared cell side) :=
  ⟨(shared_inner surface cell side).symm ▸ checked.inside, checked.fresh⟩

/-- Equal original cell indices and opposite-side vertices identify the same original signed dual occurrence. -/
private theorem eq_of_outer (surface : Manifold gluing orders)
    {first last : SignedGenerator owner.internalEdges.length} (index : first.index = last.index)
    (vertex : outer surface first = outer surface last) : first = last := by
  cases first with
  | mk firstIndex firstReversed =>
      cases last with
      | mk lastIndex lastReversed =>
          cases index
          exact congrArg (SignedGenerator.mk firstIndex) (surface.incidence.cellVertex_orientation firstIndex vertex)

/-- Equal original cell indices and positive-star vertices identify their same signed dual occurrence. -/
private theorem eq_of_inner (surface : Manifold gluing orders)
    {first last : SignedGenerator owner.internalEdges.length} (index : first.index = last.index)
    (vertex : inner surface first = inner surface last) : first = last := by
  have inverse_eq : first.inverse = last.inverse := eq_of_outer surface index vertex
  exact first.inverse_inverse.symm.trans ((congrArg SignedGenerator.inverse inverse_eq).trans last.inverse_inverse)

/-- Retain an original selected shared-cell occurrence in the same fresh exhaustive star word. -/
abbrev StarCut (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool)
    (closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true) :=
  Selection.SignedGenerator.Occurrence (shared cell side).inverse
    (starWord surface (surface.incidence.cellVertex cell (!side)) closed false)

/-- Read the selected fresh-star shared occurrence from its same original exhaustive closed link. -/
@[expose] def newOccurrence (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool)
    (closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true) :
    Selection.SignedGenerator.Occurrence (shared cell side).inverse
      (starWord surface (surface.incidence.cellVertex cell (!side)) closed false) := by
  cases side
  · exact starOccurrence surface cell true closed
  · exact starOccurrence surface cell false closed

/-- Compute the new original star's proper complementary arc by removing its selected opposite shared occurrence. -/
@[expose] def newArc (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool)
    (closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true)
    (cut : StarCut surface cell side closed) :
    List (SignedGenerator owner.internalEdges.length) :=
  cut.after ++ cut.before

/-- The computed new arc and reversed old shared occurrence are an actual cyclic rotation of that same original star. -/
@[expose] def newRotation (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool)
    (closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true)
    (cut : StarCut surface cell side closed) :
    Selection.WordRotation (starWord surface (surface.incidence.cellVertex cell (!side)) closed false)
      (newArc surface cell side closed cut ++ SignedWord.reverse [shared cell side]) :=
  cut.rotationLast

/-- The fresh star's computed complementary arc retains a proper nonempty original cell word. -/
theorem newArc_nonempty (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool)
    (closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true)
    (cut : StarCut surface cell side closed) :
    newArc surface cell side closed cut ≠ [] := by
  intro empty
  have original := rotatedStar_path surface _ closed false (newRotation surface cell side closed cut)
  have single := WordVertexPath.castWord
    (congrArg (fun remaining => remaining ++ SignedWord.reverse [shared cell side]) empty) original
  exact surface.incidence.dualEdge_nonloop cell (!(!side))
    ((WordVertexPath.single_finish single).symm.trans (WordVertexPath.head_start single))

/-- The computed new complementary arc contains exactly the other signed occurrences of its original star. -/
theorem newArc_mem (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool)
    (closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true)
    (cut : StarCut surface cell side closed)
    (letter : SignedGenerator owner.internalEdges.length) :
    letter ∈ newArc surface cell side closed cut ↔
      inner surface letter = surface.incidence.cellVertex cell (!side) ∧ letter ≠ (shared cell side).inverse :=
  (cut.rest_mem (starWord_nodup surface _ closed) letter).trans
    (Iff.intro (fun member => ⟨(starWord_mem surface _ closed letter).mp member.1, member.2⟩)
      (fun member => ⟨(starWord_mem surface _ closed letter).mpr member.1, member.2⟩))

/-- The new star's computed complementary arc has no repeated original signed cell occurrence. -/
theorem newArc_nodup (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool)
    (closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true)
    (cut : StarCut surface cell side closed) :
    (newArc surface cell side closed cut).Nodup :=
  cut.rest_nodup (starWord_nodup surface _ closed)

/-- The old frontier can meet the fresh original vertex only at its selected original shared occurrence. -/
theorem Attachment.old_contact {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {cell : Fin owner.internalEdges.length} {side : Bool} (checked : Attachment surface vertices cell side)
    {letter : SignedGenerator owner.internalEdges.length} (frontier : Frontier surface vertices letter)
    (touches : outer surface letter = surface.incidence.cellVertex cell (!side)) : letter = shared cell side := by
  have index := checked.cells letter.index letter.inverse.reversed
    ((inner_inverse surface letter).trans touches) ((outer_inverse surface letter).symm ▸ frontier.1)
  exact eq_of_outer surface index touches

/-- The fresh original star meets the old selected region only at its same opposite shared-cell occurrence. -/
theorem Attachment.new_contact {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {cell : Fin owner.internalEdges.length} {side : Bool} (checked : Attachment surface vertices cell side)
    {letter : SignedGenerator owner.internalEdges.length}
    (incident : inner surface letter = surface.incidence.cellVertex cell (!side))
    (touches : outer surface letter ∈ vertices) : letter = (shared cell side).inverse :=
  eq_of_inner surface (checked.cells letter.index letter.reversed incident touches)
    (incident.trans ((inner_inverse surface (shared cell side)).trans (shared_outer surface cell side)).symm)

/-- The selected old occurrence is exactly the old frontier removed when the fresh original vertex cell is added. -/
theorem Attachment.frontier_update {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {cell : Fin owner.internalEdges.length} {side : Bool} (checked : Attachment surface vertices cell side)
    (letter : SignedGenerator owner.internalEdges.length) :
    ((Frontier surface vertices letter ∧ letter ≠ shared cell side) ∨
      (inner surface letter = surface.incidence.cellVertex cell (!side) ∧ letter ≠ (shared cell side).inverse)) ↔
        Frontier surface (surface.incidence.cellVertex cell (!side) :: vertices) letter := by
  constructor
  · intro member
    rcases member with old | fresh
    · refine ⟨List.Mem.tail _ old.1.1, ?_⟩
      intro outside
      rcases Membership.mem_cons.mp outside with same | retained
      · exact old.2 (checked.old_contact old.1 same)
      · exact old.1.2 retained
    · refine ⟨Membership.mem_cons.mpr (.inl fresh.1), ?_⟩
      intro outside
      rcases Membership.mem_cons.mp outside with same | retained
      · exact inner_ne_outer surface letter (fresh.1.trans same.symm)
      · exact fresh.2 (checked.new_contact fresh.1 retained)
  · intro frontier
    rcases Membership.mem_cons.mp frontier.1 with fresh | old
    · refine .inr ⟨fresh, ?_⟩
      intro same
      have original := ((outer_inverse surface (shared cell side)).trans (shared_inner surface cell side)).symm
        ▸ checked.inside
      exact frontier.2 (List.Mem.tail _ ((congrArg (outer surface) same).symm ▸ original))
    · refine .inl ⟨⟨old, fun outside => frontier.2 (List.Mem.tail _ outside)⟩, ?_⟩
      intro same
      have outside := (congrArg (outer surface) same).trans (shared_outer surface cell side)
      exact frontier.2 (Membership.mem_cons.mpr (.inl outside))

/-- The new complementary arc starts at the old selected occurrence's same original initial face. -/
theorem new_anchor (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool)
    (closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true)
    (cut : StarCut surface cell side closed) :
    (rotatedStar surface _ closed false (newRotation surface cell side closed cut)).anchor =
      (Vertices.SignedGenerator.vertexEdge surface.incidence.dualEdge (shared cell side)).start := by
  have paths := WordVertexPath.split (newArc surface cell side closed cut) (SignedWord.reverse [shared cell side])
    (rotatedStar_path surface _ closed false (newRotation surface cell side closed cut))
  have retained := WordVertexPath.single_finish paths.2
  rewrite [Vertices.SignedGenerator.vertexEdge_inverse] at retained
  exact retained

/-- The new complementary arc ends at the selected old occurrence's same original final face. -/
theorem new_arc_last (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length) (side : Bool)
    (closed : (orders (surface.incidence.cellVertex cell (!side))).closed = true)
    (cut : StarCut surface cell side closed) :
    arcLast surface _ closed false (newArc surface cell side closed cut) [shared cell side]
        (newRotation surface cell side closed cut) =
      (Vertices.SignedGenerator.vertexEdge surface.incidence.dualEdge (shared cell side)).finish :=
  WordVertexPath.single_finish (arc_paths surface _ closed false (newArc surface cell side closed cut)
    [shared cell side] (newRotation surface cell side closed cut)).2

/-- Both original endpoints of a retained internal cell occur in each of its two actual incident face parents. -/
theorem cell_touches (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length)
    (vertexSide faceSide : Bool) : Touches (owner := owner) [surface.incidence.cellVertex cell vertexSide]
      (surface.incidence.corner (.interior cell faceSide)).face := by
  cases vertexSide <;> cases faceSide
  · exact ⟨(surface.incidence.corner (.interior cell false)).position, List.mem_cons_self⟩
  · refine ⟨Corner.nextPosition (surface.incidence.corner (.interior cell true)).position,
      Membership.mem_singleton.mpr ?_⟩
    exact surface.incidence.mate_next_vertex _ _ (surface.incidence.mate_internal_corner cell false)
  · refine ⟨Corner.nextPosition (surface.incidence.corner (.interior cell false)).position,
      Membership.mem_singleton.mpr ?_⟩
    exact surface.incidence.mate_next_vertex _ _ (surface.incidence.mate_internal_corner cell true)
  · exact ⟨(surface.incidence.corner (.interior cell true)).position, List.mem_cons_self⟩

/-- Original single-vertex face contact transports through its actual membership in the retained vertex region. -/
theorem Touches.of_member {vertices : List (Fin vertexCount)} {vertex : Fin vertexCount} {face : Fin faceCount}
    (member : vertex ∈ vertices) (contact : Touches (owner := owner) [vertex] face) :
    Touches (owner := owner) vertices face := by
  obtain ⟨position, same⟩ := contact
  exact ⟨position, (Membership.mem_singleton.mp same).symm ▸ member⟩

/-- The complete original cell intersection is exactly the selected bounded internal cell. -/
theorem Attachment.cell_intersection {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {cell : Fin owner.internalEdges.length} {side : Bool} (checked : Attachment surface vertices cell side)
    (other : Fin owner.internalEdges.length) :
    (∃ reversed : Bool, inner surface ⟨other, reversed⟩ = surface.incidence.cellVertex cell (!side) ∧
      outer surface ⟨other, reversed⟩ ∈ vertices) ↔ other = cell := by
  constructor
  · intro contact
    obtain ⟨reversed, incident, member⟩ := contact
    exact checked.cells other reversed incident member
  · intro same
    cases same
    exact ⟨side, rfl, checked.inside⟩

/-- The complete original face intersection is exactly the two distinct cached parents of the selected shared cell. -/
theorem Attachment.face_intersection {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {cell : Fin owner.internalEdges.length} {side : Bool} (checked : Attachment surface vertices cell side)
    (face : Fin faceCount) :
    (Touches (owner := owner) [surface.incidence.cellVertex cell (!side)] face ∧
      Touches (owner := owner) vertices face) ↔
      face = (surface.incidence.corner (.interior cell side)).face ∨
        face = (surface.incidence.corner (.interior cell (!side))).face := by
  constructor
  · intro contact
    exact checked.faces face contact.1 contact.2
  · intro face_eq
    rcases face_eq with same | same
    · cases same
      exact ⟨cell_touches surface cell (!side) side,
        Touches.of_member checked.inside (cell_touches surface cell side side)⟩
    · cases same
      exact ⟨cell_touches surface cell (!side) (!side),
        Touches.of_member checked.inside (cell_touches surface cell side (!side))⟩

/-- Read both actual cached original face parents of each signed shared cell, in their retained arc order. -/
@[expose] def arcFaces (surface : Manifold gluing orders)
    (shared : List (SignedGenerator owner.internalEdges.length)) : List (Fin faceCount) :=
  shared.map (fun letter => (surface.incidence.corner (.interior letter.index letter.reversed)).face) ++
    shared.map (fun letter => (surface.incidence.corner (.interior letter.index (!letter.reversed))).face)

/-- The complete oriented cell contact is exactly the retained original shared arc. -/
@[expose] def ArcCells (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (vertex : Fin vertexCount) (shared : List (SignedGenerator owner.internalEdges.length)) : Prop :=
  ∀ index : Fin owner.internalEdges.length, ∀ reversed : Bool,
    (inner surface ⟨index, reversed⟩ ∈ vertices ∧ outer surface ⟨index, reversed⟩ = vertex) ↔
      (⟨index, reversed⟩ : SignedGenerator owner.internalEdges.length) ∈ shared

/-- The complete original face contact is contained in the same retained shared arc's original cached face parents. -/
@[expose] def ArcFaces (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (vertex : Fin vertexCount) (shared : List (SignedGenerator owner.internalEdges.length)) : Prop :=
  ∀ face : Fin faceCount, Touches (owner := owner) [vertex] face → Touches (owner := owner) vertices face →
    face ∈ arcFaces surface shared

/-- Decide all original bounded oriented cell contacts for the retained shared arc. -/
instance arcCellsDecidable (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (vertex : Fin vertexCount) (shared : List (SignedGenerator owner.internalEdges.length)) :
    Decidable (ArcCells surface vertices vertex shared) :=
  inferInstanceAs (Decidable (∀ index : Fin owner.internalEdges.length, ∀ reversed : Bool,
    (inner surface ⟨index, reversed⟩ ∈ vertices ∧ outer surface ⟨index, reversed⟩ = vertex) ↔
      (⟨index, reversed⟩ : SignedGenerator owner.internalEdges.length) ∈ shared))

/-- Decide full original face-contact exclusion through the same three-corner and retained arc banks. -/
instance arcFacesDecidable (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (vertex : Fin vertexCount) (shared : List (SignedGenerator owner.internalEdges.length)) :
    Decidable (ArcFaces surface vertices vertex shared) :=
  inferInstanceAs (Decidable (∀ face : Fin faceCount, Touches (owner := owner) [vertex] face →
    Touches (owner := owner) vertices face → face ∈ arcFaces surface shared))

set_option genInjectivity false in
/-- A fresh original closed star meets the old region exactly along its retained contiguous shared arc.

Cell contact is checked in both original signed orientations. Face contact
excludes every original face outside the actual shared cells' cached parents.
The separate retained word cuts certify contiguity and proper complementary
arcs; no contraction or metric observation is among these conditions.
-/
structure ArcAttachment (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (vertex : Fin vertexCount) (shared : List (SignedGenerator owner.internalEdges.length)) : Prop where
  /-- The original new star center is absent from the old retained region. -/
  fresh : vertex ∉ vertices
  /-- The same original vertex has its exhaustive closed link. -/
  closed : (orders vertex).closed = true
  /-- Exactly the retained oriented shared cells join the old region to the new vertex. -/
  cells : ArcCells surface vertices vertex shared
  /-- No further original face contact joins the two regions. -/
  faces : ArcFaces surface vertices vertex shared

/-- Check every finite original region contact condition for a proper-arc attachment. -/
instance arcAttachmentDecidable (surface : Manifold gluing orders) (vertices : List (Fin vertexCount))
    (vertex : Fin vertexCount) (shared : List (SignedGenerator owner.internalEdges.length)) :
    Decidable (ArcAttachment surface vertices vertex shared) :=
  if fresh : vertex ∉ vertices then
    if closed : (orders vertex).closed = true then
      if cells : ArcCells surface vertices vertex shared then
        if faces : ArcFaces surface vertices vertex shared then .isTrue ⟨fresh, closed, cells, faces⟩
        else .isFalse (fun checked => faces checked.faces)
      else .isFalse (fun checked => cells checked.cells)
    else .isFalse (fun checked => closed checked.closed)
  else .isFalse (fun checked => fresh checked.fresh)

/-- Each retained shared occurrence reads its same old region vertex and fresh opposite vertex. -/
theorem ArcAttachment.contact {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {vertex : Fin vertexCount} {shared : List (SignedGenerator owner.internalEdges.length)}
    (checked : ArcAttachment surface vertices vertex shared) (letter : SignedGenerator owner.internalEdges.length) :
    letter ∈ shared ↔ inner surface letter ∈ vertices ∧ outer surface letter = vertex :=
  (checked.cells letter.index letter.reversed).symm

/-- Adding the fresh original star removes the retained shared arc and inserts its other original occurrences. -/
theorem ArcAttachment.frontier_update {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {vertex : Fin vertexCount} {shared : List (SignedGenerator owner.internalEdges.length)}
    (checked : ArcAttachment surface vertices vertex shared) (letter : SignedGenerator owner.internalEdges.length) :
    ((Frontier surface vertices letter ∧ letter ∉ shared) ∨
      (inner surface letter = vertex ∧ letter.inverse ∉ shared)) ↔
        Frontier surface (vertex :: vertices) letter := by
  constructor
  · intro member
    rcases member with old | added
    · refine ⟨List.Mem.tail _ old.1.1, ?_⟩
      intro outside
      rcases Membership.mem_cons.mp outside with same | retained
      · exact old.2 ((checked.contact letter).mpr ⟨old.1.1, same⟩)
      · exact old.1.2 retained
    · refine ⟨Membership.mem_cons.mpr (.inl added.1), ?_⟩
      intro outside
      rcases Membership.mem_cons.mp outside with same | retained
      · exact inner_ne_outer surface letter (added.1.trans same.symm)
      · exact added.2 ((checked.contact letter.inverse).mpr
          ⟨(inner_inverse surface letter).symm ▸ retained, (outer_inverse surface letter).trans added.1⟩)
  · intro frontier
    rcases Membership.mem_cons.mp frontier.1 with added | retained
    · refine .inr ⟨added, ?_⟩
      intro opposite
      have old := (checked.contact letter.inverse).mp opposite
      exact frontier.2 (List.Mem.tail _ ((inner_inverse surface letter) ▸ old.1))
    · refine .inl ⟨⟨retained, fun outside => frontier.2 (List.Mem.tail _ outside)⟩, ?_⟩
      intro sharedMember
      exact frontier.2 (Membership.mem_cons.mpr (.inl ((checked.contact letter).mp sharedMember).2))

/-- The full original cell intersection is exactly the bounded indices of the retained shared arc. -/
theorem ArcAttachment.cell_intersection {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {vertex : Fin vertexCount} {shared : List (SignedGenerator owner.internalEdges.length)}
    (checked : ArcAttachment surface vertices vertex shared) (index : Fin owner.internalEdges.length) :
    (∃ reversed : Bool, inner surface ⟨index, reversed⟩ = vertex ∧ outer surface ⟨index, reversed⟩ ∈ vertices) ↔
      index ∈ shared.map SignedGenerator.index := by
  constructor
  · intro contact
    obtain ⟨reversed, inside, outside⟩ := contact
    let letter : SignedGenerator owner.internalEdges.length := ⟨index, reversed⟩
    have member := (checked.contact letter.inverse).mpr
      ⟨(inner_inverse surface letter).symm ▸ outside, (outer_inverse surface letter).trans inside⟩
    exact Map.mem_map.mpr ⟨letter.inverse, member, rfl⟩
  · intro member
    obtain ⟨letter, sharedMember, same⟩ := Map.mem_map.mp member
    have contact := (checked.contact letter).mp sharedMember
    refine ⟨letter.inverse.reversed, ?_, ?_⟩
    · exact same ▸ (inner_inverse surface letter).trans contact.2
    · exact same ▸ ((outer_inverse surface letter).symm ▸ contact.1)

/-- Every shared original face parent touches both the fresh star and the old region, with no additional contacts. -/
theorem ArcAttachment.face_intersection {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {vertex : Fin vertexCount} {shared : List (SignedGenerator owner.internalEdges.length)}
    (checked : ArcAttachment surface vertices vertex shared) (face : Fin faceCount) :
    (Touches (owner := owner) [vertex] face ∧ Touches (owner := owner) vertices face) ↔
      face ∈ arcFaces surface shared := by
  constructor
  · intro contact
    exact checked.faces face contact.1 contact.2
  · intro member
    rcases Membership.mem_append.mp member with first | last
    · obtain ⟨letter, member, same⟩ := Map.mem_map.mp first
      have contact := (checked.contact letter).mp member
      cases same
      exact ⟨contact.2 ▸ cell_touches surface letter.index letter.reversed letter.reversed,
        Touches.of_member contact.1 (cell_touches surface letter.index (!letter.reversed) letter.reversed)⟩
    · obtain ⟨letter, member, same⟩ := Map.mem_map.mp last
      have contact := (checked.contact letter).mp member
      cases same
      exact ⟨contact.2 ▸ cell_touches surface letter.index letter.reversed (!letter.reversed),
        Touches.of_member contact.1 (cell_touches surface letter.index (!letter.reversed) (!letter.reversed))⟩

/-- Adopt the same retained new-star block cut when its cyclic outside pieces are the exact reversed shared arc. -/
@[expose] def arcRotation {surface : Manifold gluing orders} {vertex : Fin vertexCount}
    {closed : (orders vertex).closed = true} {shared complement : List (SignedGenerator owner.internalEdges.length)}
    (cut : Selection.WordBlock complement (starWord surface vertex closed false))
    (aligned : cut.after ++ cut.before = SignedWord.reverse shared) :
    Selection.WordRotation (starWord surface vertex closed false) (complement ++ SignedWord.reverse shared) :=
  { cut.rotation with target_eq := (congrArg (complement ++ ·) aligned).symm.trans cut.rotation.target_eq }

/-- Rotation preserves the same original star's absence of repeated signed occurrences. -/
private theorem rotated_unique (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed false) word) : word.Nodup := by
  have perm := Permutation.append_swap rotation.first rotation.last []
  rewrite [List.append_nil, List.append_nil] at perm
  exact rotation.target_eq.symm ▸ Permutation.nodup perm (rotation.source_eq ▸ starWord_nodup surface vertex closed)

/-- A retained proper complement consists exactly of the same new star occurrences outside the reversed shared arc. -/
theorem complement_mem (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (shared complement : List (SignedGenerator owner.internalEdges.length))
    (rotation : Selection.WordRotation (starWord surface vertex closed false)
      (complement ++ SignedWord.reverse shared)) (letter : SignedGenerator owner.internalEdges.length) :
    letter ∈ complement ↔ inner surface letter = vertex ∧ letter.inverse ∉ shared := by
  have parts := Permutation.nodup_append_parts (rotated_unique surface vertex closed rotation)
  have membership := VertexRotation.WordRotation.mem_iff rotation letter
  constructor
  · intro member
    refine ⟨(starWord_mem surface vertex closed letter).mp
      (membership.mp (Membership.mem_append.mpr (.inl member))), ?_⟩
    intro opposite
    exact parts.2.2 letter member letter ((SignedWord.mem_reverse letter shared).mpr opposite) rfl
  · intro incident
    rcases Membership.mem_append.mp (membership.mpr ((starWord_mem surface vertex closed letter).mpr incident.1))
      with member | opposite
    · exact member
    · exact False.elim (incident.2 ((SignedWord.mem_reverse letter shared).mp opposite))

/-- The same retained new-star complement has no repeated original signed occurrence. -/
theorem complement_nodup (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (shared complement : List (SignedGenerator owner.internalEdges.length))
    (rotation : Selection.WordRotation (starWord surface vertex closed false)
      (complement ++ SignedWord.reverse shared)) : complement.Nodup :=
  (Permutation.nodup_append_parts (rotated_unique surface vertex closed rotation)).1

/-- A nonempty shared path identifies the same original initial face in both retained parallel arcs. -/
theorem arc_anchor {edges : Fin owner.internalEdges.length → Stokes.OrientedEdge faceCount}
    {shared : List (SignedGenerator owner.internalEdges.length)} (nonempty : shared ≠ [])
    {first second last otherLast : Fin faceCount} (original : WordVertexPath.Path edges shared first last)
    (other : WordVertexPath.Path edges shared second otherLast) : first = second := by
  cases shared with
  | nil => exact False.elim (nonempty rfl)
  | cons head tail => exact (WordVertexPath.head_start original).trans (WordVertexPath.head_start other).symm

/-- Shared arc indices remain unique because all their same original signed occurrences face the same new vertex. -/
private theorem shared_indices_unique (surface : Manifold gluing orders) (vertex : Fin vertexCount) :
    ∀ {shared : List (SignedGenerator owner.internalEdges.length)}, shared.Nodup →
      (∀ letter ∈ shared, outer surface letter = vertex) → (shared.map SignedGenerator.index).Nodup
  | [], _, _ => .nil
  | head :: tail, unique, contact => by
      have parts := List.pairwise_cons.mp unique
      refine List.pairwise_cons.mpr ⟨?_, shared_indices_unique surface vertex parts.2
        (fun letter member => contact letter (List.Mem.tail head member))⟩
      intro index member same
      obtain ⟨letter, member, indexEq⟩ := Map.mem_map.mp member
      have equal := eq_of_outer surface (same.trans indexEq.symm)
        ((contact head List.mem_cons_self).trans (contact letter (List.Mem.tail head member)).symm)
      exact parts.1 letter member equal

end Purelib.Topology.Surface.Triangulation.StarPatch

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.SignedWord (SignedGenerator)
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

set_option genInjectivity false in
/-- A finite original dual-star patch retains its region, ordered frontier and proper original-cell shelling.

Every attachment adds a fresh closed original vertex cell with no additional
cell or face contact outside its proper shared arc. The old frontier split
and new star cut retain their actual bounded original occurrences. The new
frontier and derived schedule consume those same cuts without repeating
the exhaustive-link search. This owner contains no contraction or metric
filling certificate.
-/
inductive StarPatch (surface : Manifold gluing orders) :
    List (Fin vertexCount) → List (SignedGenerator owner.internalEdges.length) → Fin faceCount → Type where
  /-- One exhaustive closed original vertex star is the initial patch. -/
  | single (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) :
      StarPatch surface [vertex] (Contraction.starWord surface vertex closed false)
        (surface.links vertex).first.face
  /-- Start at a retained cyclic cut of the same exhaustive original star and its actual original face anchor. -/
  | rotated (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
      {word : List (SignedGenerator owner.internalEdges.length)}
      (rotation : Selection.WordRotation (Contraction.starWord surface vertex closed false) word) :
      StarPatch surface [vertex] word (Contraction.rotatedStar surface vertex closed false rotation).anchor
  /-- Sew a fresh original star along the retained actual frontier occurrence under full original contact conditions. -/
  | sew {vertices : List (Fin vertexCount)} {word : List (SignedGenerator owner.internalEdges.length)}
      {base : Fin faceCount} (previous : StarPatch surface vertices word base)
      (cell : Fin owner.internalEdges.length) (side : Bool) (checked : StarPatch.Attachment surface vertices cell side)
      (located : Selection.SignedGenerator.Occurrence (StarPatch.shared cell side) word)
      (cut : StarPatch.StarCut surface cell side checked.closed) :
      StarPatch surface (surface.incidence.cellVertex cell (!side) :: vertices)
        (located.before ++ (StarPatch.newArc surface cell side checked.closed cut ++ located.after)) base

  /-- Sew a proper contiguous original frontier arc to the reverse arc of the same original fresh closed star. -/
  | sewArc {vertices : List (Fin vertexCount)} {word : List (SignedGenerator owner.internalEdges.length)}
      {base : Fin faceCount} (previous : StarPatch surface vertices word base)
      (vertex : Fin vertexCount) (shared complement : List (SignedGenerator owner.internalEdges.length))
      (checked : StarPatch.ArcAttachment surface vertices vertex shared)
      (located : Selection.WordBlock shared word)
      (shared_nonempty : shared ≠ []) (complement_nonempty : complement ≠ [])
      (cut : Selection.WordBlock complement (Contraction.starWord surface vertex checked.closed false))
      (aligned : cut.after ++ cut.before = SignedWord.reverse shared) :
      StarPatch surface (vertex :: vertices) (located.before ++ (complement ++ located.after)) base

constructive_injectivity StarPatch

namespace StarPatch

open Purelib.Topology.Surface.Word.Vertices
open Purelib.Topology.Surface.Triangulation.Contraction
open Purelib.Data.List

/-- Every original vertex retained by the patch occurs exactly once in its selected region. -/
theorem vertices_nodup {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) : vertices.Nodup := by
  induction patch with
  | single vertex closed => exact Nodup.nodup_singleton vertex
  | rotated vertex closed rotation => exact Nodup.nodup_singleton vertex
  | sew previous cell side checked located cut retained =>
      exact List.pairwise_cons.mpr ⟨fun vertex member same => checked.fresh (same.symm ▸ member), retained⟩
  | sewArc previous vertex shared complement checked located proper remaining cut aligned retained =>
      exact List.pairwise_cons.mpr ⟨fun old member same => checked.fresh (same.symm ▸ member), retained⟩

/-- Every selected original patch vertex retains its same exhaustive closed original link. -/
theorem vertices_closed {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) (vertex : Fin vertexCount) (member : vertex ∈ vertices) :
    (orders vertex).closed = true := by
  induction patch with
  | single first closed => exact (Membership.mem_singleton.mp member) ▸ closed
  | rotated first closed rotation => exact (Membership.mem_singleton.mp member) ▸ closed
  | sew previous cell side checked located cut retained =>
      rcases Membership.mem_cons.mp member with same | inside
      · exact same ▸ checked.closed
      · exact retained inside
  | sewArc previous first shared complement checked located proper remaining cut aligned retained =>
      rcases Membership.mem_cons.mp member with same | inside
      · exact same ▸ checked.closed
      · exact retained inside

/-- Read the exact original internal cells swallowed by the retained star attachments. -/
@[expose] def internalCells {surface : Manifold gluing orders} :
    {vertices : List (Fin vertexCount)} → {word : List (SignedGenerator owner.internalEdges.length)} →
      {base : Fin faceCount} → StarPatch surface vertices word base → List (Fin owner.internalEdges.length)
  | _, _, _, .single _ _ => []
  | _, _, _, .rotated _ _ _ => []
  | _, _, _, .sew previous index _ _ _ _ => index :: previous.internalCells
  | _, _, _, .sewArc previous _ shared _ _ _ _ _ _ _ =>
      shared.map SignedGenerator.index ++ previous.internalCells

/-- Every swallowed original cell has both of its same original endpoint vertices in the selected patch region. -/
theorem internal_member {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) (index : Fin owner.internalEdges.length) :
    index ∈ patch.internalCells ↔
      surface.incidence.cellVertex index false ∈ vertices ∧ surface.incidence.cellVertex index true ∈ vertices := by
  induction patch with
  | single vertex closed =>
      constructor
      · intro impossible; nomatch impossible
      · intro endpoints
        exact False.elim (surface.incidence.cellVertex_ne index false
          ((Membership.mem_singleton.mp endpoints.1).trans (Membership.mem_singleton.mp endpoints.2).symm))
  | rotated vertex closed rotation =>
      constructor
      · intro impossible; nomatch impossible
      · intro endpoints
        exact False.elim (surface.incidence.cellVertex_ne index false
          ((Membership.mem_singleton.mp endpoints.1).trans (Membership.mem_singleton.mp endpoints.2).symm))
  | sew previous cell side checked located cut retained =>
      constructor
      · intro member
        rcases Membership.mem_cons.mp member with same | member
        · cases same
          cases side
          · exact ⟨List.Mem.tail _ checked.inside, List.mem_cons_self⟩
          · exact ⟨List.mem_cons_self, List.Mem.tail _ checked.inside⟩
        · have original := retained.mp member
          exact ⟨List.Mem.tail _ original.1, List.Mem.tail _ original.2⟩
      · intro endpoints
        rcases Membership.mem_cons.mp endpoints.1 with firstNew | firstOld
        · rcases Membership.mem_cons.mp endpoints.2 with lastNew | lastOld
          · exact False.elim (surface.incidence.cellVertex_ne index false (firstNew.trans lastNew.symm))
          · exact Membership.mem_cons.mpr (.inl (checked.cells index true firstNew lastOld))
        · rcases Membership.mem_cons.mp endpoints.2 with lastNew | lastOld
          · exact Membership.mem_cons.mpr (.inl (checked.cells index false lastNew firstOld))
          · exact List.Mem.tail cell (retained.mpr ⟨firstOld, lastOld⟩)

  | sewArc previous vertex shared complement checked located proper remaining cut aligned retained =>
      constructor
      · intro member
        rcases Membership.mem_append.mp member with sharedMember | oldMember
        · have contact := (checked.cell_intersection index).mpr sharedMember
          obtain ⟨reversed, incident, outside⟩ := contact
          cases reversed
          · exact ⟨List.Mem.tail _ outside, Membership.mem_cons.mpr (.inl incident)⟩
          · exact ⟨Membership.mem_cons.mpr (.inl incident), List.Mem.tail _ outside⟩
        · have old := retained.mp oldMember
          exact ⟨List.Mem.tail _ old.1, List.Mem.tail _ old.2⟩
      · intro endpoints
        rcases Membership.mem_cons.mp endpoints.1 with firstNew | firstOld
        · rcases Membership.mem_cons.mp endpoints.2 with lastNew | lastOld
          · exact False.elim (surface.incidence.cellVertex_ne index false (firstNew.trans lastNew.symm))
          · exact Membership.mem_append.mpr (.inl
              ((checked.cell_intersection index).mp ⟨true, firstNew, lastOld⟩))
        · rcases Membership.mem_cons.mp endpoints.2 with lastNew | lastOld
          · exact Membership.mem_append.mpr (.inl
              ((checked.cell_intersection index).mp ⟨false, lastNew, firstOld⟩))
          · exact Membership.mem_append.mpr (.inr (retained.mpr ⟨firstOld, lastOld⟩))

/-- A connected retained star region has at least its number of selected vertices minus one swallowed original cells.

Each proper attachment contributes its nonempty shared arc. Multiple-cell
attachments may create additional internal adjacency, so no tree equality
is asserted for the generalized patch family.
-/
theorem vertices_length_le {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) : vertices.length ≤ patch.internalCells.length + 1 := by
  induction patch with
  | single vertex closed => exact Nat.le_refl 1
  | rotated vertex closed rotation => exact Nat.le_refl 1
  | sew previous cell side checked located cut retained => exact Nat.succ_le_succ retained
  | @sewArc oldVertices word base previous vertex shared complement checked located proper remaining cut aligned
      retained =>
      change oldVertices.length + 1 ≤ (shared.map SignedGenerator.index ++ previous.internalCells).length + 1
      rewrite [Append.length_append, Map.length_map]
      cases shared with
      | nil => exact False.elim (proper rfl)
      | cons head tail =>
          change oldVertices.length + 1 ≤ (tail.length + 1) + previous.internalCells.length + 1
          omega0

/-- The computed frontier is duplicate-free and consists exactly of the separating original signed cell occurrences. -/
theorem boundary_laws {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) :
    word.Nodup ∧ ∀ letter, letter ∈ word ↔ Frontier surface vertices letter := by
  induction patch with
  | single vertex closed =>
      refine ⟨starWord_nodup surface vertex closed, ?_⟩
      intro letter
      constructor
      · intro member
        have inside := (starWord_mem surface vertex closed letter).mp member
        refine ⟨Membership.mem_singleton.mpr inside, ?_⟩
        intro outside
        exact inner_ne_outer surface letter (inside.trans (Membership.mem_singleton.mp outside).symm)
      · intro frontier
        exact (starWord_mem surface vertex closed letter).mpr (Membership.mem_singleton.mp frontier.1)
  | rotated vertex closed rotation =>
      refine ⟨rotated_unique surface vertex closed rotation, ?_⟩
      intro letter
      constructor
      · intro member
        have inside := (starWord_mem surface vertex closed letter).mp
          ((VertexRotation.WordRotation.mem_iff rotation letter).mp member)
        refine ⟨Membership.mem_singleton.mpr inside, ?_⟩
        intro outside
        exact inner_ne_outer surface letter (inside.trans (Membership.mem_singleton.mp outside).symm)
      · intro frontier
        exact (VertexRotation.WordRotation.mem_iff rotation letter).mpr
          ((starWord_mem surface vertex closed letter).mpr (Membership.mem_singleton.mp frontier.1))
  | @sew vertices word base previous cell side checked located cut retained =>
      have fresh : ∀ letter ∈ newArc surface cell side checked.closed cut, letter ∉ word := by
        intro letter member original
        have newVertex := (newArc_mem surface cell side checked.closed cut letter).mp member
        exact checked.fresh (newVertex.1 ▸ ((retained.2 letter).mp original).1)
      refine ⟨located.replace_nodup retained.1 (newArc_nodup surface cell side checked.closed cut) fresh, ?_⟩
      intro letter
      apply Iff.trans (located.replace_mem _ letter)
      apply Iff.trans ?_ (checked.frontier_update letter)
      constructor
      · intro member
        rcases member with context | added
        · have old := (located.deleted_mem retained.1 letter).mp context
          exact .inl ⟨(retained.2 letter).mp old.1, old.2⟩
        · exact .inr ((newArc_mem surface cell side checked.closed cut letter).mp added)
      · intro member
        rcases member with old | added
        · exact .inl ((located.deleted_mem retained.1 letter).mpr ⟨(retained.2 letter).mpr old.1, old.2⟩)
        · exact .inr ((newArc_mem surface cell side checked.closed cut letter).mpr added)

  | @sewArc vertices word base previous vertex shared complement checked located proper remaining cut aligned
      retained =>
      let rotation := arcRotation cut aligned
      have fresh : ∀ letter ∈ complement, letter ∉ word := by
        intro letter member original
        have incident := (complement_mem surface vertex checked.closed shared complement rotation letter).mp member
        exact checked.fresh (incident.1 ▸ ((retained.2 letter).mp original).1)
      refine ⟨located.replace_nodup retained.1
        (complement_nodup surface vertex checked.closed shared complement rotation) fresh, ?_⟩
      intro letter
      apply Iff.trans (located.replace_mem complement letter)
      apply Iff.trans ?_ (checked.frontier_update letter)
      constructor
      · intro member
        rcases member with context | added
        · have old := (located.deleted_mem retained.1 letter).mp context
          exact .inl ⟨(retained.2 letter).mp old.1, old.2⟩
        · exact .inr ((complement_mem surface vertex checked.closed shared complement rotation letter).mp added)
      · intro member
        rcases member with old | added
        · exact .inl ((located.deleted_mem retained.1 letter).mpr ⟨(retained.2 letter).mpr old.1, old.2⟩)
        · exact .inr ((complement_mem surface vertex checked.closed shared complement rotation letter).mpr added)

/-- Every computed original patch frontier has no repeated signed cell occurrence. -/
theorem boundary_nodup {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) : word.Nodup := patch.boundary_laws.1

/-- Actual frontier membership is equivalent to separation of the two same original vertex cells. -/
theorem frontier {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) (letter : SignedGenerator owner.internalEdges.length) :
    letter ∈ word ↔ Frontier surface vertices letter := patch.boundary_laws.2 letter

/-- Each actual swallowed original internal cell appears exactly once in the retained geometric shelling. -/
theorem internal_nodup {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) : patch.internalCells.Nodup := by
  induction patch with
  | single vertex closed => exact .nil
  | rotated vertex closed rotation => exact .nil
  | sew previous cell side checked located cut retained =>
      refine List.pairwise_cons.mpr ⟨?_, retained⟩
      intro other member same
      have endpoints := (previous.internal_member other).mp member
      have sharedEndpoints := same.symm ▸ endpoints
      cases side
      · exact checked.fresh sharedEndpoints.2
      · exact checked.fresh sharedEndpoints.1

  | sewArc previous vertex shared complement checked located proper remaining cut aligned retained =>
      apply Nodup.nodup_append (shared_indices_unique surface vertex (located.nodup previous.boundary_nodup)
        (fun letter member => ((checked.contact letter).mp member).2)) retained
      intro first firstMember last lastMember same
      have contact := (checked.cell_intersection first).mpr firstMember
      obtain ⟨reversed, incident, outside⟩ := contact
      have old := (previous.internal_member last).mp lastMember
      have endpoints := same.symm ▸ old
      cases reversed
      · exact checked.fresh (incident ▸ endpoints.2)
      · exact checked.fresh (incident ▸ endpoints.1)

/-- A computed original patch frontier never contains both orientations of the same retained cell. -/
theorem no_reverse {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) (letter : SignedGenerator owner.internalEdges.length)
    (member : letter ∈ word) : letter.inverse ∉ word := by
  intro opposite
  have first := (patch.frontier letter).mp member
  have second := (patch.frontier letter.inverse).mp opposite
  exact first.2 ((inner_inverse surface letter) ▸ second.1)

/-- Neither orientation of an actual swallowed original cell remains on the computed frontier. -/
theorem internal_not_frontier {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) (index : Fin owner.internalEdges.length)
    (inside : index ∈ patch.internalCells) (reversed : Bool) :
    (⟨index, reversed⟩ : SignedGenerator owner.internalEdges.length) ∉ word := by
  intro member
  have endpoints := (patch.internal_member index).mp inside
  have outside := ((patch.frontier ⟨index, reversed⟩).mp member).2
  cases reversed
  · exact outside endpoints.1
  · exact outside endpoints.2

/-- Compute the selected actual frontier split and append a fresh original star under its finite contact conditions. -/
@[expose] def attach {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) (cell : Fin owner.internalEdges.length) (side : Bool)
    (checked : Attachment surface vertices cell side) :
    Σ' boundary : List (SignedGenerator owner.internalEdges.length),
      StarPatch surface (surface.incidence.cellVertex cell (!side) :: vertices) boundary base :=
  let member := (patch.frontier (shared cell side)).mpr checked.frontier
  let located := Selection.SignedGenerator.locate (shared cell side) word
    (Surgery.SignedGenerator.occurrences_positive _ _ member)
  let cut := newOccurrence surface cell side checked.closed
  ⟨located.before ++ (newArc surface cell side checked.closed cut ++ located.after),
    .sew patch cell side checked located cut⟩

/-- Sew the two supplied original block cuts after checking their full original cell and face contact.

The old frontier split and new-star split are retained unchanged. Matching
the new star's outside pieces to the exact reversed shared arc certifies the
proper attachment; the outer boundary is computed from their same caches.
-/
@[expose] def attachArc {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) (vertex : Fin vertexCount)
    {shared complement : List (SignedGenerator owner.internalEdges.length)}
    (checked : ArcAttachment surface vertices vertex shared) (located : Selection.WordBlock shared word)
    (cut : Selection.WordBlock complement (starWord surface vertex checked.closed false))
    (shared_nonempty : shared ≠ []) (complement_nonempty : complement ≠ [])
    (aligned : cut.after ++ cut.before = SignedWord.reverse shared) :
    Σ' boundary : List (SignedGenerator owner.internalEdges.length),
      StarPatch surface (vertex :: vertices) boundary base :=
  ⟨located.before ++ (complement ++ located.after),
    .sewArc patch vertex shared complement checked located shared_nonempty complement_nonempty cut aligned⟩

/-- Derive an actual finite contraction from the original proper star-patch shelling, without a boundary premise. -/
@[expose] def schedule {surface : Manifold gluing orders} :
    {vertices : List (Fin vertexCount)} → {word : List (SignedGenerator owner.internalEdges.length)} →
      {base : Fin faceCount} → StarPatch surface vertices word base → Contraction surface word base
  | _, _, _, .single vertex closed =>
      .cell vertex closed false ⟨[], starWord surface vertex closed false, rfl, (List.append_nil _).symm⟩
  | _, _, _, .rotated vertex closed rotation => .cell vertex closed false rotation
  | _, _, _, .sew previous index side checked located cut =>
      let original := schedule previous
      let paths := located.paths original.path
      let rotation := newRotation surface index side checked.closed cut
      let enter := paths.1.castFinish (new_anchor surface index side checked.closed cut).symm
      let leave := paths.2.castStart (new_arc_last surface index side checked.closed cut).symm
      Contraction.peel _ checked.closed false (newArc surface index side checked.closed cut) [shared index side]
        (newArc_nonempty surface index side checked.closed cut) (by intro impossible; cases impossible) rotation
        located.before located.after enter leave (original.cast located.equation rfl)

  | _, _, _, .sewArc previous vertex shared complement checked located proper remaining cut aligned =>
      let original := schedule previous
      let paths := WordVertexPath.split located.before (shared ++ located.after)
        (WordVertexPath.castWord located.equation original.path)
      let rest := WordVertexPath.split shared located.after paths.2
      let rotation := arcRotation cut aligned
      let arcs := arc_paths surface vertex checked.closed false complement shared rotation
      let anchor := arc_anchor proper rest.1 arcs.2
      let last := (WordVertexPath.endpoint_eq arcs.2).symm.trans
        ((congrArg (WordVertexPath.endpoint surface.incidence.dualEdge shared) anchor).symm.trans
          (WordVertexPath.endpoint_eq rest.1))
      Contraction.peel vertex checked.closed false complement shared remaining proper rotation
        located.before located.after (paths.1.castFinish anchor) (rest.2.castStart last.symm)
        (original.cast located.equation rfl)

/-- The derived contraction crosses exactly the selected original patch vertices with positive orientation. -/
theorem schedule_occurrences {surface : Manifold gluing orders} {vertices : List (Fin vertexCount)}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (patch : StarPatch surface vertices word base) : patch.schedule.occurrences = vertices.map (fun vertex =>
      (vertex, false)) := by
  induction patch with
  | single vertex closed => rfl
  | rotated vertex closed rotation => rfl
  | sew previous cell side checked located cut retained =>
      change (_, false) :: (Contraction.cast _ _ previous.schedule).occurrences = _
      rewrite [Contraction.cast_occurrences, retained]
      rfl

  | sewArc previous vertex shared complement checked located proper remaining cut aligned retained =>
      change (vertex, false) :: (Contraction.cast _ _ previous.schedule).occurrences = _
      rewrite [Contraction.cast_occurrences, retained]
      rfl

end StarPatch

end Purelib.Topology.Surface.Triangulation
