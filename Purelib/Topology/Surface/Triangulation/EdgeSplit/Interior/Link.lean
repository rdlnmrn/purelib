module

import Purelib.Topology.Surface.Triangulation.Link.Path
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Gluing
public import Purelib.Topology.Surface.Triangulation.Corners
public import Purelib.Topology.Surface.Triangulation.Insertion.Link
import Purelib.Data.List.Chain
import Purelib.Data.List.Nodup
import Purelib.Data.List.Flatten
import Purelib.Data.List.GetD
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Actual vertex stars after interior edge subdivision

Each original opposite corner has its ordered two-sector refinement in its
same original face parent. The appended vertex follows the four actual child
corners through both radial cells and both halves of the selected original
interior cell.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation.Insertion
  (oldVertex newVertex oldVertex_ne_newVertex oldVertex_injective)
open Purelib.Data.List
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- The two original selected face parents remain distinct in either order. -/
theorem original_parent_faces_ne (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) :
    (checked.corner (.interior selected parent)).face ≠
      (checked.corner (.interior selected (!parent))).face := by
  cases parent
  · exact (original_faces_ne checked selected).symm
  · exact original_faces_ne checked selected

/-- Every original outgoing occurrence retains its exact injected original vertex. -/
theorem edgeCorner_vertex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) : (edgeCorner checked selected original).vertex = oldVertex original.vertex := by
  by_cases first : original = checked.corner (.interior selected false)
  · rewrite [first, edgeCorner_source]
    unfold Corner.vertex
    rewrite [faces_parent]
    rfl
  · by_cases second : original = checked.corner (.interior selected true)
    · rewrite [second, edgeCorner_source]
      unfold Corner.vertex
      rewrite [faces_parent]
      rfl
    · have edges := edgeCorner_edge checked selected original
        (by intro parent; cases parent; exact first; exact second)
      exact congrArg Stokes.OrientedEdge.start edges

/-- The first refined occurrence selects the original parent's reversed radial corner only at its opposite vertex. -/
@[expose] def firstCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) : Corner (ofEdge checked selected) :=
  if original = (checked.corner (.interior selected false)).previous then radialCorner checked selected false true
  else if original = (checked.corner (.interior selected true)).previous then radialCorner checked selected true true
  else edgeCorner checked selected original

/-- Each original opposite corner begins with its same face parent's reversed radial corner. -/
theorem firstCorner_previous_source (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) :
    firstCorner checked selected (checked.corner (.interior selected parent)).previous =
      radialCorner checked selected parent true := by
  cases parent
  · dsimp only [firstCorner]
    rewrite [ite_eq_left rfl]
    rfl
  · have different : (checked.corner (.interior selected true)).previous ≠
        (checked.corner (.interior selected false)).previous := by
      intro same
      have faces := congrArg (fun corner : Corner owner => corner.face) same
      exact original_faces_ne checked selected faces
    dsimp only [firstCorner]
    rewrite [ite_eq_right different, ite_eq_left rfl]
    rfl

/-- A corner in one selected parent is distinct from every opposite corner in the other selected parent. -/
theorem corner_ne_other_previous (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) (original : Corner owner)
    (sameFace : original.face = (checked.corner (.interior selected parent)).face) :
    original ≠ (checked.corner (.interior selected (!parent))).previous := by
  intro same
  have faces := congrArg (fun corner : Corner owner => corner.face) same
  exact original_parent_faces_ne checked selected parent (sameFace.symm.trans faces)

/-- Each selected parent's first-corner refinement tests only that same original parent's opposite corner. -/
theorem firstCorner_parent (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (original : Corner owner)
    (sameFace : original.face = (checked.corner (.interior selected parent)).face) :
    firstCorner checked selected original =
      if original = (checked.corner (.interior selected parent)).previous then
        radialCorner checked selected parent true else edgeCorner checked selected original := by
  have other := corner_ne_other_previous checked selected parent original sameFace
  cases parent
  · change original ≠ (checked.corner (.interior selected true)).previous at other
    dsimp only [firstCorner]
    rewrite [ite_eq_right other]
    rfl
  · change original ≠ (checked.corner (.interior selected false)).previous at other
    dsimp only [firstCorner]
    rewrite [ite_eq_right other]
    rfl

/-- Each selected original first endpoint retains its exact outgoing child occurrence as its first sector. -/
theorem firstCorner_source (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) : firstCorner checked selected (checked.corner (.interior selected parent)) =
      edgeCorner checked selected (checked.corner (.interior selected parent)) := by
  rewrite [firstCorner_parent checked selected parent _ rfl]
  have different : checked.corner (.interior selected parent) ≠
      (checked.corner (.interior selected parent)).previous := by
    intro same
    exact (Corner.previous_position_ne _).1 (congrArg Corner.position same).symm
  rewrite [ite_eq_right different]
  rfl

/-- Each selected original second endpoint retains its exact outgoing child occurrence as its first sector. -/
theorem firstCorner_next_source (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) : firstCorner checked selected (checked.corner (.interior selected parent)).next =
      edgeCorner checked selected (checked.corner (.interior selected parent)).next := by
  rewrite [firstCorner_parent checked selected parent (checked.corner (.interior selected parent)).next rfl]
  have different : (checked.corner (.interior selected parent)).next ≠
      (checked.corner (.interior selected parent)).previous := by
    intro same
    exact (Corner.previous_position_ne _).2 (congrArg Corner.position same).symm
  rewrite [ite_eq_right different]
  rfl

/-- A radial corner reads its original opposite endpoint or the same appended interior vertex. -/
theorem radialCorner_vertex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent reversed : Bool) : (radialCorner checked selected parent reversed).vertex =
      if reversed then oldVertex (checked.corner (.interior selected parent)).previous.vertex
      else newVertex vertexCount := by
  cases reversed
  · change SewnPrimitiveFaces.corner
      ((ofEdge checked selected).faces (childFace checked selected (childPosition parent 0))) 1 = _
    rewrite [faces_parent]
    rfl
  · change SewnPrimitiveFaces.corner
      ((ofEdge checked selected).faces (childFace checked selected (childPosition parent 1))) 2 = _
    rewrite [faces_parent]
    rfl

/-- Every first refined occurrence retains the same original vertex. -/
theorem firstCorner_vertex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) : (firstCorner checked selected original).vertex = oldVertex original.vertex := by
  dsimp only [firstCorner]
  split
  · rename_i same
    rewrite [same, radialCorner_vertex]
    rfl
  · split
    · rename_i same
      rewrite [same, radialCorner_vertex]
      rfl
    · exact edgeCorner_vertex checked selected original

/-- Each original corner keeps its ordered one- or two-sector refinement at the same original parent. -/
@[expose] def cornerFiber (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) : List (Corner (ofEdge checked selected)) :=
  if original = (checked.corner (.interior selected false)).previous ∨
      original = (checked.corner (.interior selected true)).previous then
    [firstCorner checked selected original, edgeCorner checked selected original]
  else [edgeCorner checked selected original]

/-- A corner in one selected parent tests only that same parent's actual opposite-corner refinement. -/
theorem cornerFiber_parent (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (original : Corner owner)
    (sameFace : original.face = (checked.corner (.interior selected parent)).face) :
    cornerFiber checked selected original =
      if original = (checked.corner (.interior selected parent)).previous then
        [firstCorner checked selected original, edgeCorner checked selected original]
      else [edgeCorner checked selected original] := by
  have other := corner_ne_other_previous checked selected parent original sameFace
  cases parent
  · change original ≠ (checked.corner (.interior selected true)).previous at other
    dsimp only [cornerFiber]
    by_cases own : original = (checked.corner (.interior selected false)).previous
    · rewrite [ite_eq_left (Or.inl own), ite_eq_left own]
      rfl
    · rewrite [ite_eq_right (fun cases => cases.elim own other), ite_eq_right own]
      rfl
  · change original ≠ (checked.corner (.interior selected false)).previous at other
    dsimp only [cornerFiber]
    by_cases own : original = (checked.corner (.interior selected true)).previous
    · rewrite [ite_eq_left (Or.inr own), ite_eq_left own]
      rfl
    · rewrite [ite_eq_right (fun cases => cases.elim other own), ite_eq_right own]
      rfl

/-- Each selected parent's first endpoint retains its exact singleton target occurrence. -/
theorem cornerFiber_source (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) : cornerFiber checked selected (checked.corner (.interior selected parent)) =
      [⟨childFace checked selected (childPosition parent 0), 0⟩] := by
  rewrite [cornerFiber_parent checked selected parent _ rfl,
    ite_eq_right (fun same => (Corner.previous_position_ne _).1 (congrArg Corner.position same).symm),
      edgeCorner_source]
  rfl

/-- Each selected parent's second endpoint retains its exact singleton target occurrence. -/
theorem cornerFiber_next (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) : cornerFiber checked selected (checked.corner (.interior selected parent)).next =
      [⟨childFace checked selected (childPosition parent 1), 1⟩] := by
  rewrite [cornerFiber_parent checked selected parent (checked.corner (.interior selected parent)).next rfl,
    ite_eq_right (fun same => (Corner.previous_position_ne _).2 (congrArg Corner.position same).symm), edgeCorner_next]
  rfl

/-- Each selected parent's opposite corner retains both target occurrences in its actual original link order. -/
theorem cornerFiber_previous (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) : cornerFiber checked selected (checked.corner (.interior selected parent)).previous =
      [⟨childFace checked selected (childPosition parent 1), 2⟩,
        ⟨childFace checked selected (childPosition parent 0), 2⟩] := by
  rewrite [cornerFiber_parent checked selected parent (checked.corner (.interior selected parent)).previous rfl,
    ite_eq_left rfl,
    firstCorner_previous_source, edgeCorner_previous]
  rfl

/-- The four actual child corners around the appended interior point form its cycle order. -/
@[expose] def newOrder (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    LinkOrder (ofEdge checked selected) :=
  .cycle [radialCorner checked selected false false, halfCorner checked selected 1 false,
    radialCorner checked selected true false, halfCorner checked selected 0 true]

/-- Both original selected face banks and the appended star partition the same four nominal child-face banks. -/
theorem child_corners_partition (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    List.Perm
      ((((Corner.faceEnumeration owner (checked.corner (.interior selected false)).face).flatMap
        (cornerFiber checked selected)) ++
        ((Corner.faceEnumeration owner (checked.corner (.interior selected true)).face).flatMap
          (cornerFiber checked selected))) ++ (newOrder checked selected).corners)
      (([childFace checked selected (childPosition false 0), childFace checked selected (childPosition false 1),
        childFace checked selected (childPosition true 0), childFace checked selected (childPosition true 1)] :
        List (Fin (faceCount + 3))).flatMap (Corner.faceEnumeration (ofEdge checked selected))) := by
  let old (parent : Bool) := (Corner.faceEnumeration owner (checked.corner (.interior selected parent)).face).flatMap
    (cornerFiber checked selected)
  let cycled (parent : Bool) := [checked.corner (.interior selected parent),
    (checked.corner (.interior selected parent)).next,
    (checked.corner (.interior selected parent)).previous].flatMap (cornerFiber checked selected)
  have rotate (parent : Bool) : List.Perm (old parent) (cycled parent) :=
    Permutation.flatMap (cornerFiber checked selected)
      (Corner.faceEnumeration_cycle (checked.corner (.interior selected parent)))
  have retained : List.Perm (old false ++ old true) (cycled false ++ cycled true) :=
    .trans (Permutation.append_right (old true) (rotate false)) (Permutation.append_left (cycled false) (rotate true))
  apply (Permutation.append_right (newOrder checked selected).corners retained).trans
  change List.Perm
    (((cornerFiber checked selected (checked.corner (.interior selected false)) ++
      (cornerFiber checked selected (checked.corner (.interior selected false)).next ++
        (cornerFiber checked selected (checked.corner (.interior selected false)).previous ++ []))) ++
      (cornerFiber checked selected (checked.corner (.interior selected true)) ++
        (cornerFiber checked selected (checked.corner (.interior selected true)).next ++
          (cornerFiber checked selected (checked.corner (.interior selected true)).previous ++ [])))) ++
      (newOrder checked selected).corners) _
  rewrite [cornerFiber_source, cornerFiber_source, cornerFiber_next, cornerFiber_next,
    cornerFiber_previous, cornerFiber_previous]
  let occurrence (parent : Bool) (half : Fin 2) (position : Fin 3) : Corner (ofEdge checked selected) :=
    ⟨childFace checked selected (childPosition parent half), position⟩
  change List.Perm
    [occurrence false 0 0, occurrence false 1 1, occurrence false 1 2, occurrence false 0 2,
      occurrence true 0 0, occurrence true 1 1, occurrence true 1 2, occurrence true 0 2,
      occurrence false 0 1, occurrence false 1 0, occurrence true 0 1, occurrence true 1 0]
    [occurrence false 0 0, occurrence false 0 1, occurrence false 0 2,
      occurrence false 1 0, occurrence false 1 1, occurrence false 1 2,
      occurrence true 0 0, occurrence true 0 1, occurrence true 0 2,
      occurrence true 1 0, occurrence true 1 1, occurrence true 1 2]
  apply List.Perm.cons
  refine .trans (Permutation.symm (Permutation.move_head (occurrence false 0 1)
    [occurrence false 1 1, occurrence false 1 2, occurrence false 0 2,
      occurrence true 0 0, occurrence true 1 1, occurrence true 1 2, occurrence true 0 2] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence false 0 2)
    [occurrence false 1 1, occurrence false 1 2] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence false 1 0)
    [occurrence false 1 1, occurrence false 1 2, occurrence true 0 0,
      occurrence true 1 1, occurrence true 1 2, occurrence true 0 2] _)) (.cons _ ?_)
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  refine .trans (Permutation.symm (Permutation.move_head (occurrence true 0 1)
    [occurrence true 1 1, occurrence true 1 2, occurrence true 0 2] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence true 0 2)
    [occurrence true 1 1, occurrence true 1 2] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence true 1 0)
    [occurrence true 1 1, occurrence true 1 2] _)) (.cons _ ?_)
  exact Permutation.refl _

/-- Each actual radial mate executes the opposite orientation of its same parent's appended cell. -/
theorem mate_radialCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent reversed : Bool) :
    (incidence checked selected).mate (radialCorner checked selected parent reversed) =
      some (radialCorner checked selected parent (!reversed)) := by
  unfold Incidence.mate OccurrenceIncidence.mate
  have hslot : (incidence checked selected).toOccurrenceIncidence.slot
      (radialCorner checked selected parent reversed) =
        slotOfCorner checked selected (radialCorner checked selected parent reversed) :=
    incidence_slot checked selected _
  rewrite [hslot, slotOfCorner_radialCorner]
  change some ((incidence checked selected).corner (radialSlot checked selected parent (!reversed))) = _
  rewrite [incidence_corner, cornerOfSlot_radialSlot]
  rfl

/-- Each actual half-cell mate executes the opposite orientation of its same selected half. -/
theorem mate_halfCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (half : Fin 2) (reversed : Bool) :
    (incidence checked selected).mate (halfCorner checked selected half reversed) =
      some (halfCorner checked selected half (!reversed)) := by
  unfold Incidence.mate OccurrenceIncidence.mate
  have hslot : (incidence checked selected).toOccurrenceIncidence.slot
      (halfCorner checked selected half reversed) =
        slotOfCorner checked selected (halfCorner checked selected half reversed) :=
    incidence_slot checked selected _
  rewrite [hslot, slotOfCorner_half]
  change some ((incidence checked selected).corner (.interior (halfIndex checked selected half) (!reversed))) = _
  rewrite [incidence_corner, cornerOfSlot_half]
  rfl

/-- The first radial crossing reaches its same parent's second-child new-point occurrence. -/
theorem successor_radial_new (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) : (incidence checked selected).successor (radialCorner checked selected parent false) =
      some (halfCorner checked selected (if parent then 0 else 1) parent) := by
  change Option.map Corner.next ((incidence checked selected).mate (radialCorner checked selected parent false)) = _
  rewrite [mate_radialCorner]
  cases parent <;> rfl

/-- Each selected half crossing reaches the opposite parent's first-child new-point occurrence. -/
theorem successor_half_new (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) :
    (incidence checked selected).successor (halfCorner checked selected (if parent then 0 else 1) parent) =
      some (radialCorner checked selected (!parent) false) := by
  change Option.map Corner.next
    ((incidence checked selected).mate (halfCorner checked selected (if parent then 0 else 1) parent)) = _
  rewrite [mate_halfCorner]
  cases parent <;> rfl

/-- Each second-child half occurrence in the new cycle reads the same appended interior vertex. -/
theorem halfCorner_new_vertex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) :
    (halfCorner checked selected (if parent then 0 else 1) parent).vertex = newVertex vertexCount := by
  cases parent
  · change SewnPrimitiveFaces.corner
      ((ofEdge checked selected).faces (childFace checked selected (childPosition false 1))) 0 = _
    rewrite [faces_parent]
    rfl
  · change SewnPrimitiveFaces.corner
      ((ofEdge checked selected).faces (childFace checked selected (childPosition true 1))) 0 = _
    rewrite [faces_parent]
    rfl

/-- Every original outgoing occurrence remains separate from either parent's new radial occurrence. -/
theorem edgeCorner_ne_radialCorner (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (original : Corner owner) (parent reversed : Bool) :
    edgeCorner checked selected original ≠ radialCorner checked selected parent reversed := by
  intro same
  have slots := congrArg (slotOfCorner checked selected) same
  rewrite [slotOfCorner_edgeCorner, slotOfCorner_radialCorner] at slots
  exact oldSlot_ne_radialSlot checked selected (checked.slot original) parent reversed slots

/-- Each new radial crossing connects the two retained sectors of its original opposite corner. -/
theorem successor_firstCorner_of_split (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) :
    (incidence checked selected).successor
      (firstCorner checked selected (checked.corner (.interior selected parent)).previous) =
        some (edgeCorner checked selected (checked.corner (.interior selected parent)).previous) := by
  rewrite [firstCorner_previous_source, edgeCorner_previous]
  change Option.map Corner.next ((incidence checked selected).mate (radialCorner checked selected parent true)) = _
  rewrite [mate_radialCorner]
  cases parent <;> rfl

/-- The four actual new-point occurrences are pairwise distinct original-parent child positions. -/
theorem newOrder_unique (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    (newOrder checked selected).corners.Nodup := by
  apply List.pairwise_cons.mpr
  constructor
  · intro corner member same
    cases member with
    | head =>
        have values := congrArg (fun corner => corner.face.val) same
        change (0 : Nat) = 1 at values
        exact Nat.zero_ne_one values
    | tail _ member =>
        cases member with
        | head =>
            have values := congrArg (fun corner => corner.face.val) same
            change (0 : Nat) = 2 at values
            exact (by decide : (0 : Nat) ≠ 2) values
        | tail _ member =>
            cases member with
            | head =>
                have values := congrArg (fun corner => corner.face.val) same
                change (0 : Nat) = 3 at values
                exact (by decide : (0 : Nat) ≠ 3) values
            | tail _ impossible => nomatch impossible
  · apply List.pairwise_cons.mpr
    constructor
    · intro corner member same
      cases member with
      | head =>
          have values := congrArg (fun corner => corner.face.val) same
          change (1 : Nat) = 2 at values
          exact (by decide : (1 : Nat) ≠ 2) values
      | tail _ member =>
          cases member with
          | head =>
              have values := congrArg (fun corner => corner.face.val) same
              change (1 : Nat) = 3 at values
              exact (by decide : (1 : Nat) ≠ 3) values
          | tail _ impossible => nomatch impossible
    · apply List.pairwise_cons.mpr
      constructor
      · intro corner member same
        cases member with
        | head =>
            have values := congrArg (fun corner => corner.face.val) same
            change (2 : Nat) = 3 at values
            exact (by decide : (2 : Nat) ≠ 3) values
        | tail _ impossible => nomatch impossible
      · exact Nodup.nodup_singleton _

/-- The actual four-corner cycle exhausts the new interior vertex.

Its ordered steps cross the retained radial cells and both selected half cells. -/
theorem newLink (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    VertexLink (incidence checked selected) (newVertex vertexCount) (newOrder checked selected) := by
  apply VertexLink.ofChain
  · intro empty
    cases empty
  · exact newOrder_unique checked selected
  · intro index
    have casesFour := (by decide : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
    rcases casesFour with first | second | third | fourth
    · cases first
      exact radialCorner_vertex checked selected false false
    · cases second
      exact halfCorner_new_vertex checked selected false
    · cases third
      exact radialCorner_vertex checked selected true false
    · cases fourth
      exact halfCorner_new_vertex checked selected true
  · intro index incident
    let corner := Corner.ofCode (ofEdge checked selected) index
    rcases corner_cases checked selected corner with ⟨original, same⟩ |
        ⟨parent, reversed, same⟩ | ⟨half, reversed, same⟩
    · have retained := (congrArg Corner.vertex same).symm.trans incident
      rewrite [edgeCorner_vertex] at retained
      exact False.elim (oldVertex_ne_newVertex original.vertex retained)
    · cases reversed
      · cases parent
        · change corner ∈ _
          rewrite [same]
          exact .head _
        · change corner ∈ _
          rewrite [same]
          exact .tail _ (.tail _ (.head _))
      · have retained := (congrArg Corner.vertex same).symm.trans incident
        rewrite [radialCorner_vertex] at retained
        exact False.elim (oldVertex_ne_newVertex _ retained)
    · rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with first | second
      · cases first
        cases reversed
        · have retained := (congrArg Corner.vertex same).symm.trans incident
          have selectedCorner := halfCorner_selected checked selected false
          change halfCorner checked selected 0 false = _ at selectedCorner
          rewrite [selectedCorner, edgeCorner_vertex] at retained
          exact False.elim (oldVertex_ne_newVertex _ retained)
        · change corner ∈ _
          rewrite [same]
          exact .tail _ (.tail _ (.tail _ (.head _)))
      · cases second
        cases reversed
        · change corner ∈ _
          rewrite [same]
          exact .tail _ (.head _)
        · have retained := (congrArg Corner.vertex same).symm.trans incident
          have selectedCorner := halfCorner_selected checked selected true
          change halfCorner checked selected 1 true = _ at selectedCorner
          rewrite [selectedCorner, edgeCorner_vertex] at retained
          exact False.elim (oldVertex_ne_newVertex _ retained)
  · exact .cons_cons (successor_radial_new checked selected false)
      (.cons_cons (successor_half_new checked selected false)
        (.cons_cons (successor_radial_new checked selected true) (.singleton _)))
  · exact successor_half_new checked selected true

/-- Advancing an unsplit outgoing occurrence in a selected parent reaches the next original fiber's first corner. -/
theorem edgeCorner_next_at (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (original : Corner owner)
    (sameFace : original.face = (checked.corner (.interior selected parent)).face)
    (different : original ≠ checked.corner (.interior selected parent)) :
    (edgeCorner checked selected original).next = firstCorner checked selected original.next := by
  let source := checked.corner (.interior selected parent)
  rcases Corner.cyclic_positions source.position original.position with first | next | previous
  · exact False.elim (different (Corner.ext sameFace first))
  · have same : original = source.next := Corner.ext sameFace next
    have cycled : source.next.next = source.previous := Corner.ext rfl (Corner.next_next_position source.position)
    rewrite [same, edgeCorner_next, cycled, firstCorner_previous_source]
    cases parent <;> rfl
  · have same : original = source.previous := Corner.ext sameFace previous
    rewrite [same, edgeCorner_previous, Corner.next_previous, firstCorner_source, edgeCorner_source]
    rfl

/-- Advancing any retained unsplit outgoing edge reaches its next original fiber's actual first corner. -/
theorem edgeCorner_next_of_ne (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) (different : ∀ parent, original ≠ checked.corner (.interior selected parent)) :
    (edgeCorner checked selected original).next = firstCorner checked selected original.next := by
  by_cases first : original.face = (checked.corner (.interior selected false)).face
  · exact edgeCorner_next_at checked selected false original first (different false)
  · by_cases second : original.face = (checked.corner (.interior selected true)).face
    · exact edgeCorner_next_at checked selected true original second (different true)
    · have notFirst : original.next ≠ (checked.corner (.interior selected false)).previous := by
        intro same
        have faces := congrArg (fun corner : Corner owner => corner.face) same
        exact first faces
      have notSecond : original.next ≠ (checked.corner (.interior selected true)).previous := by
        intro same
        have faces := congrArg (fun corner : Corner owner => corner.face) same
        exact second faces
      dsimp only [firstCorner]
      rewrite [ite_eq_right notFirst, ite_eq_right notSecond,
        edgeCorner_unchanged checked selected original first second,
        edgeCorner_unchanged checked selected original.next first second]
      rfl

/-- An unsplit outgoing mate executes its exact original cell cache through the actual target injection. -/
theorem mate_edgeCorner_of_ne (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) (different : ∀ parent, original ≠ checked.corner (.interior selected parent)) :
    (incidence checked selected).mate (edgeCorner checked selected original) =
      (checked.mate original).map (edgeCorner checked selected) := by
  unfold Incidence.mate OccurrenceIncidence.mate
  have hslot : (incidence checked selected).toOccurrenceIncidence.slot (edgeCorner checked selected original) =
      slotOfCorner checked selected (edgeCorner checked selected original) :=
    incidence_slot checked selected _
  rewrite [hslot, slotOfCorner_edgeCorner]
  have hparent : checked.toOccurrenceIncidence.slot original = checked.slot original := rfl
  rewrite [hparent]
  cases slot : checked.slot original with
  | boundary index => rfl
  | interior index reversed =>
      have notSelected : index ≠ selected := by
        intro same
        have recovered := checked.corner_slot original
        rewrite [slot, same] at recovered
        exact different reversed recovered.symm
      rewrite [oldSlot_internal checked selected index notSelected]
      change some ((incidence checked selected).corner
        (.interior (oldInternalIndex checked selected index notSelected) (!reversed))) = _
      rewrite [← oldSlot_internal checked selected index notSelected (!reversed), incidence_corner,
        cornerOfSlot_oldSlot]
      rfl

/-- Each selected source endpoint's outgoing successor retains the opposite parent's original next corner. -/
theorem successor_edgeCorner_source (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) :
    (incidence checked selected).successor (edgeCorner checked selected (checked.corner (.interior selected parent))) =
      (checked.successor (checked.corner (.interior selected parent))).map (firstCorner checked selected) := by
  have selectedCorner := halfCorner_selected checked selected parent
  rewrite [← selectedCorner]
  change Option.map Corner.next
      ((incidence checked selected).mate (halfCorner checked selected (if parent then 1 else 0) parent)) =
    Option.map (firstCorner checked selected)
      (Option.map Corner.next (checked.mate (checked.corner (.interior selected parent))))
  rewrite [mate_halfCorner, checked.mate_internal_corner]
  dsimp only [Option.map]
  rewrite [firstCorner_next_source, edgeCorner_next]
  cases parent <;> rfl

/-- Every original fiber's final corner follows its original outgoing successor to the next fiber's first corner. -/
theorem successor_edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    (incidence checked selected).successor (edgeCorner checked selected original) =
      (checked.successor original).map (firstCorner checked selected) := by
  by_cases first : original = checked.corner (.interior selected false)
  · rewrite [first]
    exact successor_edgeCorner_source checked selected false
  · by_cases second : original = checked.corner (.interior selected true)
    · rewrite [second]
      exact successor_edgeCorner_source checked selected true
    · have different : ∀ parent, original ≠ checked.corner (.interior selected parent) := by
        intro parent
        cases parent
        · exact first
        · exact second
      change Option.map Corner.next ((incidence checked selected).mate (edgeCorner checked selected original)) =
        Option.map (firstCorner checked selected) (Option.map Corner.next (checked.mate original))
      rewrite [mate_edgeCorner_of_ne checked selected original different]
      cases matched : checked.mate original with
      | none => rfl
      | some paired =>
          have pairedDifferent : ∀ parent, paired ≠ checked.corner (.interior selected parent) := by
            intro parent same
            have returned := checked.mate_twice original paired matched
            rewrite [same, checked.mate_internal_corner] at returned
            exact different (!parent) (Option.some.inj returned).symm
          exact congrArg Option.some (edgeCorner_next_of_ne checked selected paired pairedDifferent)

/-- Each first sector in a selected parent retains its same original unsplit incoming occurrence. -/
theorem firstCorner_previous_at (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (original : Corner owner)
    (sameFace : original.face = (checked.corner (.interior selected parent)).face)
    (different : original.previous ≠ checked.corner (.interior selected parent)) :
    (firstCorner checked selected original).previous = edgeCorner checked selected original.previous := by
  let source := checked.corner (.interior selected parent)
  rcases Corner.cyclic_positions source.position original.position with first | next | previous
  · have same : original = source := Corner.ext sameFace first
    rewrite [same, firstCorner_source, edgeCorner_source, edgeCorner_previous]
    rfl
  · have same : original = source.next := Corner.ext sameFace next
    exact False.elim (different ((congrArg Corner.previous same).trans (Corner.previous_next source)))
  · have same : original = source.previous := Corner.ext sameFace previous
    have cycled : source.previous.previous = source.next :=
      Corner.ext rfl (Corner.previous_previous_position source.position)
    rewrite [same, firstCorner_previous_source, cycled, edgeCorner_next]
    cases parent <;> rfl

/-- Every first sector with an unsplit incoming edge retains the exact original previous occurrence. -/
theorem firstCorner_previous_of_ne (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner)
    (different : ∀ parent, original.previous ≠ checked.corner (.interior selected parent)) :
    (firstCorner checked selected original).previous = edgeCorner checked selected original.previous := by
  by_cases first : original.face = (checked.corner (.interior selected false)).face
  · exact firstCorner_previous_at checked selected false original first (different false)
  · by_cases second : original.face = (checked.corner (.interior selected true)).face
    · exact firstCorner_previous_at checked selected true original second (different true)
    · have notFirst : original ≠ (checked.corner (.interior selected false)).previous := by
        intro same
        have faces := congrArg (fun corner : Corner owner => corner.face) same
        exact first faces
      have notSecond : original ≠ (checked.corner (.interior selected true)).previous := by
        intro same
        have faces := congrArg (fun corner : Corner owner => corner.face) same
        exact second faces
      dsimp only [firstCorner]
      rewrite [ite_eq_right notFirst, ite_eq_right notSecond,
        edgeCorner_unchanged checked selected original first second,
        edgeCorner_unchanged checked selected original.previous first second]
      rfl

/-- Every selected original second endpoint retains its original incoming predecessor through its half-cell mate. -/
theorem predecessor_firstCorner_next (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) :
    (incidence checked selected).predecessor
        (firstCorner checked selected (checked.corner (.interior selected parent)).next) =
      (checked.predecessor (checked.corner (.interior selected parent)).next).map (edgeCorner checked selected) := by
  rewrite [firstCorner_next_source, edgeCorner_next]
  change (incidence checked selected).mate _ =
    Option.map (edgeCorner checked selected) (checked.mate (checked.corner (.interior selected parent)).next.previous)
  rewrite [Corner.previous_next, checked.mate_internal_corner]
  dsimp only [Option.map]
  rewrite [edgeCorner_source]
  have incoming : (⟨childFace checked selected (childPosition parent 1), 1⟩ :
      Corner (ofEdge checked selected)).previous = halfCorner checked selected (if parent then 0 else 1) parent := by
    cases parent <;> rfl
  rewrite [incoming, mate_halfCorner]
  cases parent <;> rfl

/-- Every original fiber's first corner retains the actual original incoming predecessor. -/
theorem predecessor_firstCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    (incidence checked selected).predecessor (firstCorner checked selected original) =
      (checked.predecessor original).map (edgeCorner checked selected) := by
  by_cases first : original.previous = checked.corner (.interior selected false)
  · have same := (Corner.next_previous original).symm.trans (congrArg Corner.next first)
    rewrite [same]
    exact predecessor_firstCorner_next checked selected false
  · by_cases second : original.previous = checked.corner (.interior selected true)
    · have same := (Corner.next_previous original).symm.trans (congrArg Corner.next second)
      rewrite [same]
      exact predecessor_firstCorner_next checked selected true
    · have different : ∀ parent, original.previous ≠ checked.corner (.interior selected parent) := by
        intro parent
        cases parent
        · exact first
        · exact second
      unfold Incidence.predecessor OccurrenceIncidence.predecessor
      rewrite [firstCorner_previous_of_ne checked selected original different]
      exact mate_edgeCorner_of_ne checked selected original.previous different

/-- The reversed radial occurrences of the two original selected parents are distinct actual child corners. -/
theorem radialCorner_parents_ne (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    radialCorner checked selected false true ≠ radialCorner checked selected true true := by
  intro same
  have values := congrArg (fun corner => corner.face.val) same
  change (1 : Nat) = 3 at values
  exact (by decide : (1 : Nat) ≠ 3) values

/-- Recover each old-vertex target occurrence's exact original corner parent through the retained cell tables. -/
@[expose] def originalCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (corner : Corner (ofEdge checked selected)) : Option (Corner owner) :=
  if corner = radialCorner checked selected false true then
    some (checked.corner (.interior selected false)).previous
  else if corner = radialCorner checked selected true true then
    some (checked.corner (.interior selected true)).previous
  else (originalSlot checked selected (slotOfCorner checked selected corner)).map checked.corner

/-- Every original outgoing occurrence reads back its same exact original corner parent. -/
theorem originalCorner_edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    originalCorner checked selected (edgeCorner checked selected original) = some original := by
  dsimp only [originalCorner]
  rewrite [ite_eq_right (edgeCorner_ne_radialCorner checked selected original false true),
    ite_eq_right (edgeCorner_ne_radialCorner checked selected original true true), slotOfCorner_edgeCorner,
    originalSlot_oldSlot]
  change some (checked.corner (checked.slot original)) = some original
  rewrite [checked.corner_slot]
  rfl

/-- Each reversed radial occurrence reads its exact original opposite-corner parent. -/
theorem originalCorner_radialCorner (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) :
    originalCorner checked selected (radialCorner checked selected parent true) =
      some (checked.corner (.interior selected parent)).previous := by
  cases parent
  · dsimp only [originalCorner]
    rewrite [ite_eq_left rfl]
    rfl
  · dsimp only [originalCorner]
    rewrite [ite_eq_right (radialCorner_parents_ne checked selected).symm, ite_eq_left rfl]
    rfl

/-- Every first sector reads the same original corner parent. -/
theorem originalCorner_firstCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    originalCorner checked selected (firstCorner checked selected original) = some original := by
  dsimp only [firstCorner]
  split
  · rename_i same
    rewrite [originalCorner_radialCorner, same]
    rfl
  · split
    · rename_i same
      rewrite [originalCorner_radialCorner, same]
      rfl
    · exact originalCorner_edgeCorner checked selected original

/-- Every refinement fiber member retains the same exact original corner parent. -/
theorem originalCorner_of_fiber (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) (corner : Corner (ofEdge checked selected))
    (member : corner ∈ cornerFiber checked selected original) :
    originalCorner checked selected corner = some original := by
  unfold cornerFiber at member
  split at member
  · cases member with
    | head => exact originalCorner_firstCorner checked selected original
    | tail _ member =>
        cases member with
        | head => exact originalCorner_edgeCorner checked selected original
        | tail _ impossible => nomatch impossible
  · cases member with
    | head => exact originalCorner_edgeCorner checked selected original
    | tail _ impossible => nomatch impossible

/-- Different original corner parents have disjoint actual refinement fibers. -/
theorem cornerFiber_disjoint (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (first second : Corner owner) (different : first ≠ second) (corner : Corner (ofEdge checked selected))
    (firstMember : corner ∈ cornerFiber checked selected first) : corner ∉ cornerFiber checked selected second := by
  intro secondMember
  exact different (Option.some.inj ((originalCorner_of_fiber checked selected first corner firstMember).symm.trans
    (originalCorner_of_fiber checked selected second corner secondMember)))

/-- Every actual original refinement fiber contains distinct retained occurrences. -/
theorem cornerFiber_unique (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) : (cornerFiber checked selected original).Nodup := by
  unfold cornerFiber
  split
  · rename_i splitCorner
    apply List.pairwise_cons.mpr
    refine ⟨?_, Nodup.nodup_singleton _⟩
    intro corner member same
    cases member with
    | head =>
        rcases splitCorner with first | second
        · rewrite [first, firstCorner_previous_source] at same
          exact edgeCorner_ne_radialCorner checked selected _ false true same.symm
        · rewrite [second, firstCorner_previous_source] at same
          exact edgeCorner_ne_radialCorner checked selected _ true true same.symm
    | tail _ impossible => nomatch impossible
  · exact Nodup.nodup_singleton _

/-- Each original refinement fiber reads its same first refined corner. -/
theorem cornerFiber_head (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    (cornerFiber checked selected original).head? = some (firstCorner checked selected original) := by
  unfold cornerFiber
  split
  · rfl
  · rename_i unchanged
    have first : original ≠ (checked.corner (.interior selected false)).previous :=
      fun same => unchanged (.inl same)
    have second : original ≠ (checked.corner (.interior selected true)).previous :=
      fun same => unchanged (.inr same)
    dsimp only [firstCorner]
    rewrite [ite_eq_right first, ite_eq_right second]
    rfl

/-- Each original refinement fiber reads the same final outgoing corner for every retained fallback. -/
theorem cornerFiber_last (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) (fallback : Corner (ofEdge checked selected)) :
    (cornerFiber checked selected original).getLastD fallback = edgeCorner checked selected original := by
  unfold cornerFiber
  split <;> rfl

/-- Every actual original refinement fiber follows its derived enlarged successor relation. -/
theorem cornerFiber_chain (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    (cornerFiber checked selected original).IsChain (fun first next =>
      (incidence checked selected).successor first = some next) := by
  unfold cornerFiber
  split
  · rename_i splitCorner
    rcases splitCorner with first | second
    · rewrite [first]
      exact .cons_cons (successor_firstCorner_of_split checked selected false) (.singleton _)
    · rewrite [second]
      exact .cons_cons (successor_firstCorner_of_split checked selected true) (.singleton _)
  · exact .singleton _

/-- Each retained original outgoing occurrence belongs to its same original-parent refinement fiber. -/
theorem edgeCorner_mem_fiber (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) : edgeCorner checked selected original ∈ cornerFiber checked selected original := by
  unfold cornerFiber
  split
  · exact .tail _ (.head _)
  · exact .head _

/-- Every refinement fiber entry retains its same original vertex. -/
theorem cornerFiber_vertex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) (corner : Corner (ofEdge checked selected))
    (member : corner ∈ cornerFiber checked selected original) : corner.vertex = oldVertex original.vertex := by
  unfold cornerFiber at member
  split at member
  · cases member with
    | head => exact firstCorner_vertex checked selected original
    | tail _ member =>
        cases member with
        | head => exact edgeCorner_vertex checked selected original
        | tail _ impossible => nomatch impossible
  · cases member with
    | head => exact edgeCorner_vertex checked selected original
    | tail _ impossible => nomatch impossible

/-- Each reversed radial occurrence belongs to the refinement fiber of its exact original opposite corner. -/
theorem radialCorner_mem_fiber (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) : radialCorner checked selected parent true ∈
      cornerFiber checked selected (checked.corner (.interior selected parent)).previous := by
  have splitCorner : (checked.corner (.interior selected parent)).previous =
        (checked.corner (.interior selected false)).previous ∨
      (checked.corner (.interior selected parent)).previous =
        (checked.corner (.interior selected true)).previous := by
    cases parent
    · exact .inl rfl
    · exact .inr rfl
  unfold cornerFiber
  rewrite [ite_eq_left splitCorner, firstCorner_previous_source]
  exact .head _

/-- Every enlarged corner belongs to its exact original refinement fiber or the new interior cycle. -/
theorem cornerFiber_cases (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (corner : Corner (ofEdge checked selected)) :
    (∃ original : Corner owner, corner ∈ cornerFiber checked selected original) ∨
      corner ∈ (newOrder checked selected).corners := by
  rcases corner_cases checked selected corner with ⟨original, same⟩ |
      ⟨parent, reversed, same⟩ | ⟨half, reversed, same⟩
  · apply Or.inl
    refine ⟨original, ?_⟩
    rewrite [same]
    exact edgeCorner_mem_fiber checked selected original
  · cases reversed
    · apply Or.inr
      rewrite [same]
      cases parent
      · exact .head _
      · exact .tail _ (.tail _ (.head _))
    · apply Or.inl
      refine ⟨(checked.corner (.interior selected parent)).previous, ?_⟩
      rewrite [same]
      exact radialCorner_mem_fiber checked selected parent
  · rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with first | second
    · cases first
      cases reversed
      · have selectedCorner := halfCorner_selected checked selected false
        change halfCorner checked selected 0 false = _ at selectedCorner
        apply Or.inl
        refine ⟨checked.corner (.interior selected false), ?_⟩
        rewrite [same, selectedCorner]
        exact edgeCorner_mem_fiber checked selected _
      · apply Or.inr
        rewrite [same]
        exact .tail _ (.tail _ (.tail _ (.head _)))
    · cases second
      cases reversed
      · apply Or.inr
        rewrite [same]
        exact .tail _ (.head _)
      · have selectedCorner := halfCorner_selected checked selected true
        change halfCorner checked selected 1 true = _ at selectedCorner
        apply Or.inl
        refine ⟨checked.corner (.interior selected true), ?_⟩
        rewrite [same, selectedCorner]
        exact edgeCorner_mem_fiber checked selected _

/-- Expanding a duplicate-free original corner word preserves every actual occurrence exactly once. -/
theorem cornerFiber_flatMap_unique (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (values : List (Corner owner)) (unique : values.Nodup) : (values.flatMap (cornerFiber checked selected)).Nodup :=
  Nodup.flatMap (cornerFiber checked selected) unique
    (fun original _ => cornerFiber_unique checked selected original)
    (fun first _ second _ different corner member =>
      cornerFiber_disjoint checked selected first second different corner member)

/-- Expanding a linked original corner word follows the same retained original steps across adjacent fibers. -/
theorem cornerFiber_flatMap_chain (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (values : List (Corner owner))
    (chain : values.IsChain (fun first next => checked.successor first = some next)) :
    (values.flatMap (cornerFiber checked selected)).IsChain (fun first next =>
      (incidence checked selected).successor first = some next) :=
  Chain.flatMap (cornerFiber checked selected) (firstCorner checked selected) (edgeCorner checked selected)
    (cornerFiber_head checked selected) (cornerFiber_last checked selected) (cornerFiber_chain checked selected)
    (fun first next step => by
      rewrite [successor_edgeCorner, step]
      rfl) values chain

/-- Expanding a nonempty original word reads its actual first refined corner. -/
theorem cornerFiber_flatMap_head (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (first : Corner owner)
    (remaining : List (Corner owner)) :
    ((first :: remaining).flatMap (cornerFiber checked selected)).head? =
      some (firstCorner checked selected first) := by
  have head := cornerFiber_head checked selected first
  cases fiber : cornerFiber checked selected first with
  | nil => rewrite [fiber] at head; cases head
  | cons entry tail =>
      change (cornerFiber checked selected first ++ remaining.flatMap (cornerFiber checked selected)).head? = _
      rewrite [fiber]
      rewrite [fiber] at head
      exact head

/-- Expanding a nonempty original word reads its actual last refined corner for every retained fallback. -/
theorem cornerFiber_flatMap_last (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (first : Corner owner)
    (remaining : List (Corner owner)) (fallback : Corner (ofEdge checked selected)) :
    ((first :: remaining).flatMap (cornerFiber checked selected)).getLastD fallback =
      edgeCorner checked selected (remaining.getLastD first) := by
  induction remaining generalizing first fallback with
  | nil =>
      change (cornerFiber checked selected first ++ []).getLastD fallback = _
      rewrite [List.append_nil]
      exact cornerFiber_last checked selected first fallback
  | cons next tail retained =>
      have head := cornerFiber_flatMap_head checked selected next tail
      have last := retained next fallback
      cases word : (next :: tail).flatMap (cornerFiber checked selected) with
      | nil => rewrite [word] at head; cases head
      | cons entry rest =>
          change (cornerFiber checked selected first ++
            (next :: tail).flatMap (cornerFiber checked selected)).getLastD fallback = _
          rewrite [word, Purelib.Data.List.getLastD_append_cons, List.getLastD_cons]
          rewrite [word, List.getLastD_cons] at last
          exact last

/-- Retain an original vertex's closed or boundary-path order with its actual refinement fibers.

Each original occurrence contributes its one or two ordered child corners. -/
@[expose] def oldOrder (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : LinkOrder owner) :
    LinkOrder (ofEdge checked selected) :=
  ⟨original.closed, original.corners.flatMap (cornerFiber checked selected)⟩

/-- The expanded original vertex order retains its same actual cycle closure or boundary-path endpoints. -/
theorem oldOrder_endpoints (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (vertex : Fin vertexCount) (order : LinkOrder owner) (link : VertexLink checked vertex order) :
    (oldOrder checked selected order).Endpoints (incidence checked selected) := by
  cases originalWord : order.corners with
  | nil => exact False.elim (link.nonempty originalWord)
  | cons first tail =>
      have firstRead := cornerFiber_flatMap_head checked selected first tail
      have lastRead := cornerFiber_flatMap_last checked selected first tail (firstCorner checked selected first)
      have endpoints := link.endpoints
      unfold LinkOrder.Endpoints OccurrenceIncidence.Endpoints at endpoints
      rewrite [originalWord] at endpoints
      unfold LinkOrder.Endpoints OccurrenceIncidence.Endpoints oldOrder
      rewrite [originalWord]
      cases expandedWord : (first :: tail).flatMap (cornerFiber checked selected) with
      | nil => rewrite [expandedWord] at firstRead; cases firstRead
      | cons head remaining =>
          rewrite [expandedWord] at firstRead lastRead
          have first_eq := Option.some.inj firstRead
          rewrite [List.getLastD_cons] at lastRead
          cases closed : order.closed with
          | false =>
              rewrite [closed] at endpoints
              change checked.predecessor first = none ∧
                checked.successor (tail.getLastD first) = none at endpoints
              change (incidence checked selected).predecessor head = none ∧
                (incidence checked selected).successor (remaining.getLastD head) = none
              constructor
              · rewrite [first_eq, predecessor_firstCorner, endpoints.1]
                rfl
              · rewrite [lastRead, successor_edgeCorner, endpoints.2]
                rfl
          | true =>
              rewrite [closed] at endpoints
              change checked.successor (tail.getLastD first) = some first at endpoints
              change (incidence checked selected).successor (remaining.getLastD head) = some head
              rewrite [lastRead, successor_edgeCorner, endpoints, first_eq]
              rfl

/-- Every original vertex's actual expanded order is an exhaustive unique link in the enlarged gluing. -/
theorem oldLink (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (vertex : Fin vertexCount) (order : LinkOrder owner) (link : VertexLink checked vertex order) :
    VertexLink (incidence checked selected) (oldVertex vertex) (oldOrder checked selected order) := by
  apply VertexLink.ofChain
  · intro empty
    cases originalWord : order.corners with
    | nil => exact link.nonempty originalWord
    | cons first tail =>
        have firstRead := cornerFiber_flatMap_head checked selected first tail
        change order.corners.flatMap (cornerFiber checked selected) = [] at empty
        rewrite [originalWord] at empty
        rewrite [empty] at firstRead
        cases firstRead
  · exact cornerFiber_flatMap_unique checked selected order.corners link.unique
  · intro index
    have member := List.getElem_mem (l := (oldOrder checked selected order).corners) index.isLt
    rcases Flatten.mem_flatMap.mp member with ⟨original, originalMember, fiberMember⟩
    exact (cornerFiber_vertex checked selected original _ fiberMember).trans
      (congrArg oldVertex (link.member_vertex original originalMember))
  · intro index incident
    let corner := Corner.ofCode (ofEdge checked selected) index
    rcases cornerFiber_cases checked selected corner with ⟨original, member⟩ | newMember
    · have sourceVertex : original.vertex = vertex := oldVertex_injective _ _
        ((cornerFiber_vertex checked selected original corner member).symm.trans incident)
      have originalCovered := link.covered original.code
      unfold LinkOrder.Covered at originalCovered
      rewrite [Corner.ofCode_code] at originalCovered
      exact Flatten.mem_flatMap.mpr ⟨original, originalCovered sourceVertex, member⟩
    · have appended := (newLink checked selected).member_vertex corner newMember
      exact False.elim (oldVertex_ne_newVertex vertex (incident.symm.trans appended))
  · exact cornerFiber_flatMap_chain checked selected order.corners link.chain
  · exact oldOrder_endpoints checked selected vertex order link

/-- Cache all actual enlarged orders once, retaining each exact original order and its same closed/path convention. -/
@[expose] def orders (checked : Incidence sourceGluing) (original : VectorData (LinkOrder owner) vertexCount)
    (selected : Fin owner.internalEdges.length) : VectorData (LinkOrder (ofEdge checked selected)) (vertexCount + 1) :=
  vectorOfFn (fun vertex => if old : vertex.val < vertexCount then
    oldOrder checked selected (original ⟨vertex.val, old⟩) else newOrder checked selected)

/-- Every retained original vertex executes the actual refinement of its same cached original order. -/
theorem orders_oldVertex (checked : Incidence sourceGluing) (original : VectorData (LinkOrder owner) vertexCount)
    (selected : Fin owner.internalEdges.length) (vertex : Fin vertexCount) :
    orders checked original selected (oldVertex vertex) = oldOrder checked selected (original vertex) := by
  unfold orders
  rewrite [vectorOfFn_apply, dite_eq_left (show (oldVertex vertex).val < vertexCount from vertex.isLt)]
  rfl

/-- The new interior point executes its same retained four-corner cycle. -/
theorem orders_newVertex (checked : Incidence sourceGluing) (original : VectorData (LinkOrder owner) vertexCount)
    (selected : Fin owner.internalEdges.length) :
    orders checked original selected (newVertex vertexCount) = newOrder checked selected := by
  unfold orders
  rewrite [vectorOfFn_apply,
    dite_eq_right (show ¬ (newVertex vertexCount).val < vertexCount from Nat.lt_irrefl vertexCount)]
  rfl

/-- Interior subdivision constructs a complete enlarged surface from the same original incidence and order caches. -/
theorem manifold {original : VectorData (LinkOrder owner) vertexCount} (surface : Manifold sourceGluing original)
    (selected : Fin owner.internalEdges.length) :
    Manifold (gluing surface.incidence selected) (orders surface.incidence original selected) := by
  refine ⟨incidence surface.incidence selected, ?_⟩
  intro vertex
  by_cases retained : vertex.val < vertexCount
  · let source : Fin vertexCount := ⟨vertex.val, retained⟩
    have same : oldVertex source = vertex := Fin.ext rfl
    rewrite [← same, orders_oldVertex]
    exact oldLink surface.incidence selected source (original source) (surface.links source)
  · have same : newVertex vertexCount = vertex := by
      apply Fin.ext
      change vertexCount = vertex.val
      have bound := vertex.isLt
      omega0
    rewrite [← same, orders_newVertex]
    exact newLink surface.incidence selected

/-- The original public surface checker admits the same enlarged gluing and actual retained vertex-order cache. -/
theorem prepare_manifold {original : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold sourceGluing original) (selected : Fin owner.internalEdges.length) :
    Manifold.prepare (gluing surface.incidence selected) (orders surface.incidence original selected) =
      .surface (manifold surface selected) :=
  Manifold.prepare_of_manifold (manifold surface selected)

/-- The appended star's actual first occurrence is its same original source-parent first radial corner. -/
theorem newStar_first {original : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold sourceGluing original) (selected : Fin owner.internalEdges.length) :
    ((manifold surface selected).links (newVertex vertexCount)).first =
      radialCorner surface.incidence selected false false := by
  let target := (manifold surface selected).links (newVertex vertexCount)
  have head := congrArg List.head? target.corners_eq_first_cons_tail
  have orderHead := congrArg (fun order => order.corners.head?)
    (orders_newVertex surface.incidence original selected)
  exact (Option.some.inj (orderHead.symm.trans head)).symm

end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- The predecessor of a new radial occurrence is the other parent's new half occurrence.

The equation reverses the actual stored successor step. It preserves both
original parent indices and the complementary half-cell index.
-/
theorem predecessor_radial_new (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) :
    (incidence checked selected).predecessor (radialCorner checked selected parent false) =
      some (halfCorner checked selected (if parent then 1 else 0) (!parent)) := by
  have step := successor_half_new checked selected (!parent)
  have reversed := (incidence checked selected).predecessor_successor _ _ step
  cases parent <;> exact reversed

/-- The predecessor of a new half occurrence is its same parent's new radial occurrence.

Only the retained incidence's inverse step is used. This is a geometric
sector order readback, not an order change of a physical source word.
-/
theorem predecessor_half_new (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) (parent : Bool) :
    (incidence checked selected).predecessor
        (halfCorner checked selected (if parent then 0 else 1) parent) =
      some (radialCorner checked selected parent false) :=
  (incidence checked selected).predecessor_successor _ _ (successor_radial_new checked selected parent)

end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

end
