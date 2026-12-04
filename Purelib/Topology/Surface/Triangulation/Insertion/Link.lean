module

import Purelib.Topology.Surface.Triangulation.Link.Path
public import Purelib.Topology.Surface.Triangulation.Insertion.Gluing
public import Purelib.Topology.Surface.Triangulation.Link.Endpoints
public import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Data.List.Chain
import Purelib.Data.List.Flatten
import Purelib.Data.List.Nodup
import Purelib.Data.List.GetD
import Purelib.Data.List.Permutation
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Fin.Cases

/-!
# Actual link steps after original-face insertion

Each original corner contributes its ordered one- or two-corner refinement.
The retained old outgoing cells connect those fibers. The three corners at the
new vertex follow the actual appended radial-cell cycle.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Insertion

open Purelib.Topology.Polygon
open Purelib.Data.Fin
open Purelib.Data.List
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

variable {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- The first refined corner of an original occurrence follows its same original incoming edge. -/
@[expose] def firstCorner (selected : Fin (faceCount + 1)) (original : Corner owner) :
    Corner (ofFace owner selected) :=
  (edgeCorner selected original.previous).next

/-- The first refined corner retains the exact original vertex through the original-label injection. -/
theorem firstCorner_vertex (selected : Fin (faceCount + 1)) (original : Corner owner) :
    (firstCorner selected original).vertex = oldVertex original.vertex := by
  have endpoints := congrArg Stokes.OrientedEdge.finish (edgeCorner_edge selected original.previous)
  change (firstCorner selected original).vertex = oldVertex original.previous.next.vertex at endpoints
  rewrite [Corner.next_previous] at endpoints
  exact endpoints

/-- The last refined corner retains the exact original vertex through the original-label injection. -/
theorem edgeCorner_vertex (selected : Fin (faceCount + 1)) (original : Corner owner) :
    (edgeCorner selected original).vertex = oldVertex original.vertex :=
  congrArg Stokes.OrientedEdge.start (edgeCorner_edge selected original)

/-- Advancing an original outgoing occurrence reaches the next original corner's first refined occurrence. -/
theorem edgeCorner_next (selected : Fin (faceCount + 1)) (original : Corner owner) :
    (edgeCorner selected original).next = firstCorner selected original.next := by
  unfold firstCorner
  rewrite [Corner.previous_next]
  rfl

/-- An unchanged original face contributes a single retained corner occurrence. -/
theorem firstCorner_eq_of_unchanged (selected : Fin (faceCount + 1)) (original : Corner owner)
    (different : original.face ≠ selected) : firstCorner selected original = edgeCorner selected original := by
  unfold firstCorner edgeCorner
  rewrite [dite_eq_right (show original.previous.face ≠ selected from different), dite_eq_right different]
  apply Corner.ext
  · rfl
  · exact Corner.next_previous_position original.position

/-- Refine an original corner into its actual ordered one- or two-corner fiber. -/
@[expose] def cornerFiber (selected : Fin (faceCount + 1)) (original : Corner owner) :
    List (Corner (ofFace owner selected)) :=
  if original.face = selected then [firstCorner selected original, edgeCorner selected original]
  else [edgeCorner selected original]

/-- A selected original corner retains its incoming-child occurrence followed by its outgoing-child occurrence. -/
theorem cornerFiber_selected (selected : Fin (faceCount + 1)) (position : Fin 3) :
    cornerFiber selected (⟨selected, position⟩ : Corner owner) =
      [⟨childFace (Corner.previousPosition position), 1⟩, ⟨childFace position, 0⟩] := by
  unfold cornerFiber
  rewrite [ite_eq_left rfl]
  unfold firstCorner edgeCorner
  dsimp only [Corner.previous]
  rewrite (config := {transparency := .default}) [dite_eq_left rfl, dite_eq_left rfl]
  rfl

/-- Old outgoing-edge mates read the original retained cell and transport its same opposite occurrence. -/
theorem mate_edgeCorner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Corner owner) :
    (incidence checked selected).mate (edgeCorner selected original) =
      (checked.mate original).map (edgeCorner selected) := by
  have slotEq : (incidence checked selected).toOccurrenceIncidence.slot (edgeCorner selected original) =
      slotOfCorner checked selected (edgeCorner selected original) := incidence_slot checked selected _
  unfold Incidence.mate OccurrenceIncidence.mate
  rewrite [slotEq, slotOfCorner_edgeCorner]
  dsimp only [Incidence.slot]
  cases originalSlot : checked.toOccurrenceIncidence.slot original with
  | boundary index => rfl
  | interior index reversed =>
      change some ((incidence checked selected).corner (oldSlot selected (.interior index (!reversed)))) =
        some (edgeCorner selected (checked.corner (.interior index (!reversed))))
      rewrite [incidence_corner, cornerOfSlot_oldSlot]
      rfl

/-- The actual successor of an original fiber's last corner reaches the original successor's first refined corner. -/
theorem successor_edgeCorner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Corner owner) :
    (incidence checked selected).successor (edgeCorner selected original) =
      (checked.successor original).map (firstCorner selected) := by
  change ((incidence checked selected).mate (edgeCorner selected original)).map Corner.next =
    ((checked.mate original).map Corner.next).map (firstCorner selected)
  rewrite [mate_edgeCorner]
  cases checked.mate original with
  | none => rfl
  | some paired =>
      change some (edgeCorner selected paired).next = some (firstCorner selected paired.next)
      exact congrArg some (edgeCorner_next selected paired)

/-- The actual predecessor of an original fiber's first corner retains the original predecessor's last occurrence. -/
theorem predecessor_firstCorner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Corner owner) :
    (incidence checked selected).predecessor (firstCorner selected original) =
      (checked.predecessor original).map (edgeCorner selected) := by
  change (incidence checked selected).mate (edgeCorner selected original.previous).next.previous = _
  rewrite [Corner.previous_next]
  exact mate_edgeCorner checked selected original.previous

/-- Every radial mate reads the opposite occurrence of its same retained appended cell. -/
theorem mate_radialCorner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (position : Fin 3) (reversed : Bool) :
    (incidence checked selected).mate (radialCorner owner selected position reversed) =
      some (radialCorner owner selected position (!reversed)) := by
  have slotEq : (incidence checked selected).toOccurrenceIncidence.slot
      (radialCorner owner selected position reversed) =
      slotOfCorner checked selected (radialCorner owner selected position reversed) := incidence_slot checked selected _
  unfold Incidence.mate OccurrenceIncidence.mate
  rewrite [slotEq, slotOfCorner_radialCorner]
  change some ((incidence checked selected).corner (radialSlot owner selected position (!reversed))) = _
  rewrite [incidence_corner, cornerOfSlot_radialSlot]
  rfl

/-- The first actual refined corner of a selected original occurrence crosses its new radial cell to the last. -/
theorem successor_firstCorner_of_selected (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Corner owner) (replaced : original.face = selected) :
    (incidence checked selected).successor (firstCorner selected original) =
      some (edgeCorner selected original) := by
  have first : firstCorner selected original =
      radialCorner owner selected (Corner.previousPosition original.position) false := by
    unfold firstCorner edgeCorner
    rewrite [dite_eq_left (show original.previous.face = selected from replaced)]
    rfl
  rewrite [first]
  change ((incidence checked selected).mate
    (radialCorner owner selected (Corner.previousPosition original.position) false)).map Corner.next = _
  rewrite [mate_radialCorner]
  change some (⟨childFace (Corner.nextPosition (Corner.previousPosition original.position)), 0⟩ :
    Corner (ofFace owner selected)) = _
  rewrite [Corner.next_previous_position]
  unfold edgeCorner
  rewrite [dite_eq_left replaced]
  rfl

/-- The actual occurrence at the appended vertex retains its original child-face position. -/
@[expose] def newCorner (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) (position : Fin 3) : Corner (ofFace owner selected) :=
  ⟨childFace position, 2⟩

/-- Each new child corner reads the same appended vertex. -/
theorem newCorner_vertex (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) (position : Fin 3) :
    (newCorner owner selected position).vertex = newVertex vertexCount := by
  rcases Cases.three position with position | position | position <;> cases position <;> rfl

/-- The actual new-vertex link traverses the three child corners in their reversed child-position cycle. -/
theorem successor_newCorner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (position : Fin 3) :
    (incidence checked selected).successor (newCorner owner selected position) =
      some (newCorner owner selected (Corner.previousPosition position)) := by
  have radial : newCorner owner selected position =
      radialCorner owner selected (Corner.previousPosition position) true := by
    dsimp only [newCorner, radialCorner]
    rewrite [Corner.next_previous_position]
    rfl
  rewrite [radial]
  change ((incidence checked selected).mate
    (radialCorner owner selected (Corner.previousPosition position) true)).map Corner.next = _
  rewrite [mate_radialCorner]
  rfl

/-- Recover the exact original corner parent of each retained old-vertex occurrence.

The new-vertex corners have no original parent. -/
@[expose] def originalCorner (selected : Fin (faceCount + 1)) (corner : Corner (ofFace owner selected)) :
    Option (Corner owner) :=
  if child : corner.face.val < 3 then
    let position : Fin 3 := ⟨corner.face.val, child⟩
    if corner.position.val = 0 then some ⟨selected, position⟩
    else if corner.position.val = 1 then some ⟨selected, Corner.nextPosition position⟩
    else none
  else some ⟨originalFace selected corner.face, corner.position⟩

/-- The original outgoing occurrence retains its exact original corner parent. -/
theorem originalCorner_edgeCorner (selected : Fin (faceCount + 1)) (original : Corner owner) :
    originalCorner selected (edgeCorner selected original) = some original := by
  unfold edgeCorner
  split
  · rename_i replaced
    dsimp only [originalCorner, childFace]
    rewrite [dite_eq_left original.position.isLt]
    change some (⟨selected, original.position⟩ : Corner owner) = some original
    exact congrArg some (Corner.ext replaced.symm rfl)
  · rename_i unchanged
    dsimp only [originalCorner, oldCorner]
    rewrite [dite_eq_right (oldFace_not_child selected original.face unchanged), originalFace_oldFace]
    rfl

/-- The original incoming occurrence retains that same exact original corner parent. -/
theorem originalCorner_firstCorner (selected : Fin (faceCount + 1)) (original : Corner owner) :
    originalCorner selected (firstCorner selected original) = some original := by
  by_cases replaced : original.face = selected
  · have first : firstCorner selected original =
        (⟨childFace (Corner.previousPosition original.position), 1⟩ : Corner (ofFace owner selected)) := by
      unfold firstCorner edgeCorner
      rewrite [dite_eq_left (show original.previous.face = selected from replaced)]
      rfl
    rewrite [first]
    dsimp only [originalCorner, childFace]
    rewrite [dite_eq_left (Corner.previousPosition original.position).isLt]
    change some (⟨selected, Corner.nextPosition (Corner.previousPosition original.position)⟩ : Corner owner) =
      some original
    rewrite [Corner.next_previous_position]
    exact congrArg some (Corner.ext replaced.symm rfl)
  · rewrite [firstCorner_eq_of_unchanged selected original replaced]
    exact originalCorner_edgeCorner selected original

/-- Every retained fiber entry carries its exact original corner parent. -/
theorem originalCorner_of_fiber (selected : Fin (faceCount + 1)) (original : Corner owner)
    (corner : Corner (ofFace owner selected)) (member : corner ∈ cornerFiber selected original) :
    originalCorner selected corner = some original := by
  unfold cornerFiber at member
  split at member
  · cases member with
    | head => exact originalCorner_firstCorner selected original
    | tail _ member =>
        cases member with
        | head => exact originalCorner_edgeCorner selected original
        | tail _ impossible => nomatch impossible
  · cases member with
    | head => exact originalCorner_edgeCorner selected original
    | tail _ impossible => nomatch impossible

/-- Refinement fibers of distinct original occurrences are disjoint independently of endpoint coincidence. -/
theorem cornerFiber_disjoint (selected : Fin (faceCount + 1)) (first second : Corner owner)
    (different : first ≠ second) (corner : Corner (ofFace owner selected))
    (firstMember : corner ∈ cornerFiber selected first) : corner ∉ cornerFiber selected second := by
  intro secondMember
  exact different (Option.some.inj ((originalCorner_of_fiber selected first corner firstMember).symm.trans
    (originalCorner_of_fiber selected second corner secondMember)))

/-- Each original corner's actual refinement fiber has no repeated occurrences. -/
theorem cornerFiber_unique (selected : Fin (faceCount + 1)) (original : Corner owner) :
    (cornerFiber selected original).Nodup := by
  unfold cornerFiber
  split
  · rename_i replaced
    apply List.pairwise_cons.mpr
    refine ⟨?_, Nodup.nodup_singleton _⟩
    intro corner member same
    cases member with
    | head =>
        have positions := congrArg Corner.position same
        unfold firstCorner edgeCorner Corner.previous Corner.next at positions
        rewrite [dite_eq_left replaced, dite_eq_left replaced] at positions
        change (1 : Fin 3) = 0 at positions
        exact (by decide : (1 : Fin 3) ≠ 0) positions
    | tail _ impossible => nomatch impossible
  · exact Nodup.nodup_singleton _

/-- Expanding a duplicate-free original occurrence word preserves all original parents and their ordered fibers. -/
theorem cornerFiber_flatMap_unique (selected : Fin (faceCount + 1)) (values : List (Corner owner))
    (unique : values.Nodup) : (values.flatMap (cornerFiber selected)).Nodup :=
  Nodup.flatMap (cornerFiber selected) unique (fun original _ => cornerFiber_unique selected original)
    (fun first _ second _ different corner member => cornerFiber_disjoint selected first second different corner member)

/-- An original fiber's first retained entry is its actual incoming-edge refinement. -/
theorem cornerFiber_head (selected : Fin (faceCount + 1)) (original : Corner owner) :
    (cornerFiber selected original).head? = some (firstCorner selected original) := by
  unfold cornerFiber
  split
  · rfl
  · rename_i unchanged
    rewrite [firstCorner_eq_of_unchanged selected original unchanged]
    rfl

/-- An original fiber's last retained entry is its actual outgoing-edge refinement for every fallback. -/
theorem cornerFiber_last (selected : Fin (faceCount + 1)) (original : Corner owner)
    (fallback : Corner (ofFace owner selected)) :
    (cornerFiber selected original).getLastD fallback = edgeCorner selected original := by
  unfold cornerFiber
  split <;> rfl

/-- Each retained original fiber follows the actual enlarged gluing steps. -/
theorem cornerFiber_chain (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Corner owner) :
    (cornerFiber selected original).IsChain (fun first next =>
      (incidence checked selected).successor first = some next) := by
  unfold cornerFiber
  split
  · rename_i replaced
    exact .cons_cons (successor_firstCorner_of_selected checked selected original replaced) (.singleton _)
  · exact .singleton _

/-- The expanded original occurrence word follows the actual enlarged successor relation in its original order. -/
theorem cornerFiber_flatMap_chain (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (values : List (Corner owner))
    (original : values.IsChain (fun first next => checked.successor first = some next)) :
    (values.flatMap (cornerFiber selected)).IsChain (fun first next =>
      (incidence checked selected).successor first = some next) :=
  Chain.flatMap (cornerFiber selected) (firstCorner selected) (edgeCorner selected)
    (cornerFiber_head selected) (cornerFiber_last selected) (cornerFiber_chain checked selected)
    (fun first next step => by
      rewrite [successor_edgeCorner, step]
      rfl) values original

/-- The outgoing edge occurrence belongs to its same original corner's retained refinement fiber. -/
theorem edgeCorner_mem_fiber (selected : Fin (faceCount + 1)) (original : Corner owner) :
    edgeCorner selected original ∈ cornerFiber selected original := by
  unfold cornerFiber
  split
  · exact .tail _ (.head _)
  · exact .head _

/-- Every corner in an original refinement fiber reads that same exact injected original vertex. -/
theorem cornerFiber_vertex (selected : Fin (faceCount + 1)) (original : Corner owner)
    (corner : Corner (ofFace owner selected)) (member : corner ∈ cornerFiber selected original) :
    corner.vertex = oldVertex original.vertex := by
  unfold cornerFiber at member
  split at member
  · cases member with
    | head => exact firstCorner_vertex selected original
    | tail _ member =>
        cases member with
        | head => exact edgeCorner_vertex selected original
        | tail _ impossible => nomatch impossible
  · cases member with
    | head => exact edgeCorner_vertex selected original
    | tail _ impossible => nomatch impossible

/-- Every enlarged corner belongs to its exact original occurrence fiber or to the new-vertex child cycle. -/
theorem cornerFiber_cases (selected : Fin (faceCount + 1)) (corner : Corner (ofFace owner selected)) :
    (∃ original : Corner owner, corner ∈ cornerFiber selected original) ∨
      (∃ position : Fin 3, corner = newCorner owner selected position) := by
  rcases corner_cases selected corner with ⟨original, same⟩ | ⟨position, reversed, same⟩
  · cases same
    exact .inl ⟨original, edgeCorner_mem_fiber selected original⟩
  · cases same
    cases reversed
    · let original : Corner owner := ⟨selected, Corner.nextPosition position⟩
      have first : firstCorner selected original = radialCorner owner selected position false := by
        unfold firstCorner edgeCorner
        rewrite [dite_eq_left (show original.previous.face = selected from rfl)]
        change (⟨childFace (Corner.previousPosition (Corner.nextPosition position)), 1⟩ :
          Corner (ofFace owner selected)) = _
        rewrite [Corner.previous_next_position]
        rfl
      apply Or.inl
      refine ⟨original, ?_⟩
      unfold cornerFiber
      rewrite [ite_eq_left (show original.face = selected from rfl), ← first]
      exact .head _
    · exact .inr ⟨Corner.nextPosition position, rfl⟩

/-- Distinct retained child positions give distinct actual new-vertex corner occurrences. -/
theorem newCorner_injective (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) (first second : Fin 3)
    (same : newCorner owner selected first = newCorner owner selected second) : first = second := by
  have faces := congrArg Corner.face same
  have positions := congrArg Fin.val faces
  exact Fin.ext positions

/-- Retain the actual three-corner cycle at the appended vertex in its actual successor order. -/
@[expose] def newOrder (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) : LinkOrder (ofFace owner selected) :=
  .cycle (([0, 2, 1] : List (Fin 3)).map (newCorner owner selected))

/-- The three actual child-face corner blocks partition into the original selected fibers and the new vertex link.

The permutation preserves every nominal target corner occurrence. Its old
block uses the original face's incoming-to-outgoing fiber order; the new
block uses the actual appended radial cycle.
-/
theorem child_corners_partition (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) :
    List.Perm (((Corner.faceEnumeration owner selected).flatMap (cornerFiber selected)) ++
      (newOrder owner selected).corners)
      (([childFace 0, childFace 1, childFace 2] : List (Fin (faceCount + 3))).flatMap
        (Corner.faceEnumeration (ofFace owner selected))) := by
  let occurrence (face position : Fin 3) : Corner (ofFace owner selected) := ⟨childFace face, position⟩
  change List.Perm
    ((cornerFiber selected (⟨selected, 0⟩ : Corner owner) ++
      (cornerFiber selected (⟨selected, 1⟩ : Corner owner) ++
        (cornerFiber selected (⟨selected, 2⟩ : Corner owner) ++ []))) ++
      [occurrence 0 2, occurrence 2 2, occurrence 1 2])
    [occurrence 0 0, occurrence 0 1, occurrence 0 2,
      occurrence 1 0, occurrence 1 1, occurrence 1 2, occurrence 2 0, occurrence 2 1, occurrence 2 2]
  rewrite [cornerFiber_selected, cornerFiber_selected, cornerFiber_selected]
  change List.Perm
    [occurrence 2 1, occurrence 0 0, occurrence 0 1, occurrence 1 0, occurrence 1 1,
      occurrence 2 0, occurrence 0 2, occurrence 2 2, occurrence 1 2] _
  refine .trans (Permutation.symm (Permutation.move_head (occurrence 0 0) [occurrence 2 1] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence 0 1) [occurrence 2 1] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence 0 2)
    [occurrence 2 1, occurrence 1 0, occurrence 1 1, occurrence 2 0] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence 1 0) [occurrence 2 1] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence 1 1) [occurrence 2 1] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence 1 2)
    [occurrence 2 1, occurrence 2 0, occurrence 2 2] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence 2 0) [occurrence 2 1] _)) (.cons _ ?_)
  exact Permutation.refl _

/-- The appended vertex's retained cycle is exhaustive, unique and follows its actual radial gluing. -/
theorem newLink (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1)) :
    VertexLink (incidence checked selected) (newVertex vertexCount) (newOrder owner selected) := by
  apply VertexLink.ofChain
  · intro impossible
    cases impossible
  · exact Nodup.nodup_map_of_injective (newCorner_injective owner selected) (by decide)
  · intro index
    rcases Cases.three index with coordinate | coordinate | coordinate <;> cases coordinate
    all_goals exact newCorner_vertex owner selected _
  · intro index incident
    let corner := Corner.ofCode (ofFace owner selected) index
    rcases cornerFiber_cases selected corner with ⟨original, member⟩ | ⟨position, same⟩
    · have retained := cornerFiber_vertex selected original corner member
      exact False.elim (oldVertex_ne_newVertex original.vertex (retained.symm.trans incident))
    · change corner ∈ _
      rewrite [same]
      rcases Cases.three position with position | position | position <;> cases position
      · exact .head _
      · exact .tail _ (.tail _ (.head _))
      · exact .tail _ (.head _)
  · exact .cons_cons (successor_newCorner checked selected 0)
      (.cons_cons (successor_newCorner checked selected 2) (.singleton _))
  · exact successor_newCorner checked selected 1

/-- Expanding a nonempty original word reads its actual first refined corner. -/
theorem cornerFiber_flatMap_head (selected : Fin (faceCount + 1)) (first : Corner owner)
    (remaining : List (Corner owner)) :
    ((first :: remaining).flatMap (cornerFiber selected)).head? = some (firstCorner selected first) := by
  have head := cornerFiber_head selected first
  cases fiber : cornerFiber selected first with
  | nil => rewrite [fiber] at head; cases head
  | cons entry tail =>
      change (cornerFiber selected first ++ remaining.flatMap (cornerFiber selected)).head? = _
      rewrite [fiber]
      rewrite [fiber] at head
      exact head

/-- Expanding a nonempty original word reads its actual last refined corner for every retained fallback. -/
theorem cornerFiber_flatMap_last (selected : Fin (faceCount + 1)) (first : Corner owner)
    (remaining : List (Corner owner)) (fallback : Corner (ofFace owner selected)) :
    ((first :: remaining).flatMap (cornerFiber selected)).getLastD fallback =
      edgeCorner selected (remaining.getLastD first) := by
  induction remaining generalizing first fallback with
  | nil =>
      change (cornerFiber selected first ++ []).getLastD fallback = _
      rewrite [List.append_nil]
      exact cornerFiber_last selected first fallback
  | cons next tail retained =>
      have head := cornerFiber_flatMap_head selected next tail
      have last := retained next fallback
      cases word : (next :: tail).flatMap (cornerFiber selected) with
      | nil => rewrite [word] at head; cases head
      | cons entry rest =>
          change (cornerFiber selected first ++
            (next :: tail).flatMap (cornerFiber selected)).getLastD fallback = _
          rewrite [word, Purelib.Data.List.getLastD_append_cons, List.getLastD_cons]
          rewrite [word, List.getLastD_cons] at last
          exact last

/-- Retain an original vertex's closed or boundary-path order with its actual refinement fibers.

Each original occurrence contributes its one or two ordered child corners. -/
@[expose] def oldOrder (selected : Fin (faceCount + 1)) (original : LinkOrder owner) :
    LinkOrder (ofFace owner selected) :=
  ⟨original.closed, original.corners.flatMap (cornerFiber selected)⟩

/-- The expanded original vertex order retains its same actual cycle closure or boundary-path endpoints. -/
theorem oldOrder_endpoints (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (vertex : Fin vertexCount) (order : LinkOrder owner) (link : VertexLink checked vertex order) :
    (oldOrder selected order).Endpoints (incidence checked selected) := by
  cases originalWord : order.corners with
  | nil => exact False.elim (link.nonempty originalWord)
  | cons first tail =>
      have firstRead := cornerFiber_flatMap_head selected first tail
      have lastRead := cornerFiber_flatMap_last selected first tail (firstCorner selected first)
      have endpoints := link.endpoints
      unfold OccurrenceIncidence.Endpoints at endpoints
      rewrite [originalWord] at endpoints
      unfold LinkOrder.Endpoints OccurrenceIncidence.Endpoints oldOrder
      rewrite [originalWord]
      cases expandedWord : (first :: tail).flatMap (cornerFiber selected) with
      | nil => rewrite [expandedWord] at firstRead; cases firstRead
      | cons head remaining =>
          rewrite [expandedWord] at firstRead lastRead
          have first_eq := Option.some.inj firstRead
          rewrite [List.getLastD_cons] at lastRead
          cases closed : order.closed with
          | false =>
              rewrite [closed] at endpoints
              change (incidence checked selected).predecessor head = none ∧
                (incidence checked selected).successor (remaining.getLastD head) = none
              constructor
              · rewrite [first_eq, predecessor_firstCorner]
                exact congrArg (Option.map (edgeCorner selected)) endpoints.1
              · rewrite [lastRead, successor_edgeCorner]
                exact congrArg (Option.map (firstCorner selected)) endpoints.2
          | true =>
              rewrite [closed] at endpoints
              change (incidence checked selected).successor (remaining.getLastD head) = some head
              rewrite [lastRead, successor_edgeCorner, first_eq]
              exact congrArg (Option.map (firstCorner selected)) endpoints

/-- Every original vertex's actual expanded order is an exhaustive unique link in the enlarged gluing. -/
theorem oldLink (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (vertex : Fin vertexCount) (order : LinkOrder owner) (link : VertexLink checked vertex order) :
    VertexLink (incidence checked selected) (oldVertex vertex) (oldOrder selected order) := by
  apply VertexLink.ofChain
  · intro empty
    cases originalWord : order.corners with
    | nil => exact link.nonempty originalWord
    | cons first tail =>
        have firstRead := cornerFiber_flatMap_head selected first tail
        change order.corners.flatMap (cornerFiber selected) = [] at empty
        rewrite [originalWord] at empty
        rewrite [empty] at firstRead
        cases firstRead
  · exact cornerFiber_flatMap_unique selected order.corners link.unique
  · intro index
    have member := List.getElem_mem (l := (oldOrder selected order).corners) index.isLt
    rcases Flatten.mem_flatMap.mp member with ⟨original, originalMember, fiberMember⟩
    exact (cornerFiber_vertex selected original _ fiberMember).trans
      (congrArg oldVertex (link.member_vertex original originalMember))
  · intro index incident
    let corner := Corner.ofCode (ofFace owner selected) index
    rcases cornerFiber_cases selected corner with ⟨original, member⟩ | ⟨position, same⟩
    · have sourceVertex : original.vertex = vertex := oldVertex_injective _ _
        ((cornerFiber_vertex selected original corner member).symm.trans incident)
      have originalCovered := link.covered original.code
      unfold LinkOrder.Covered at originalCovered
      rewrite [Corner.ofCode_code] at originalCovered
      exact Flatten.mem_flatMap.mpr ⟨original, originalCovered sourceVertex, member⟩
    · have appended := newCorner_vertex owner selected position
      rewrite [← same] at appended
      exact False.elim (oldVertex_ne_newVertex vertex (incident.symm.trans appended))
  · exact cornerFiber_flatMap_chain checked selected order.corners link.chain
  · exact oldOrder_endpoints checked selected vertex order link

/-- Cache each enlarged vertex order once from the exact original order cache and its actual corner refinements. -/
@[expose] def orders (original : VectorData (LinkOrder owner) vertexCount) (selected : Fin (faceCount + 1)) :
    VectorData (LinkOrder (ofFace owner selected)) (vertexCount + 1) :=
  vectorOfFn (fun vertex => if old : vertex.val < vertexCount then
    oldOrder selected (original ⟨vertex.val, old⟩) else newOrder owner selected)

/-- Every original vertex reads the actual refinement of its same original cached order. -/
theorem orders_oldVertex (original : VectorData (LinkOrder owner) vertexCount)
    (selected : Fin (faceCount + 1)) (vertex : Fin vertexCount) :
    orders original selected (oldVertex vertex) = oldOrder selected (original vertex) := by
  unfold orders
  rewrite [vectorOfFn_apply]
  rewrite [dite_eq_left (show (oldVertex vertex).val < vertexCount from vertex.isLt)]
  rfl

/-- The appended vertex reads its same retained three-child cycle from the enlarged order cache. -/
theorem orders_newVertex (original : VectorData (LinkOrder owner) vertexCount) (selected : Fin (faceCount + 1)) :
    orders original selected (newVertex vertexCount) = newOrder owner selected := by
  unfold orders
  rewrite [vectorOfFn_apply]
  rewrite [dite_eq_right (show ¬ (newVertex vertexCount).val < vertexCount from Nat.lt_irrefl vertexCount)]
  rfl

/-- Actual original-face insertion constructs a complete surface using the same original incidence and order caches. -/
theorem manifold {original : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold sourceGluing original) (selected : Fin (faceCount + 1)) :
    Manifold (gluing surface.incidence selected) (orders original selected) := by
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

/-- The actual public surface checker admits the exact enlarged gluing and retained enlarged vertex-order cache. -/
theorem prepare_manifold {original : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold sourceGluing original) (selected : Fin (faceCount + 1)) :
    Manifold.prepare (gluing surface.incidence selected) (orders original selected) =
      .surface (manifold surface selected) :=
  Manifold.prepare_of_manifold (manifold surface selected)

/-- The appended star begins at its same original first-child new-vertex corner. -/
theorem newStar_first {original : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold sourceGluing original) (selected : Fin (faceCount + 1)) :
    ((manifold surface selected).links (newVertex vertexCount)).first = newCorner owner selected 0 := by
  let target := (manifold surface selected).links (newVertex vertexCount)
  have head := congrArg List.head? target.corners_eq_first_cons_tail
  have orderHead := congrArg (fun order => order.corners.head?) (orders_newVertex original selected)
  exact (Option.some.inj (orderHead.symm.trans head)).symm

end Purelib.Topology.Surface.Triangulation.Insertion

public section

namespace Purelib.Topology.Surface.Triangulation.Insertion

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- The actual inserted-point predecessor follows the positive child-position cycle.

The original outgoing successor uses the reversed child-position cycle.
Its retained incidence inverse therefore sends the same original child
corner to the following child, without changing either occurrence.
-/
theorem predecessor_newCorner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (position : Fin 3) :
    (incidence checked selected).predecessor (newCorner owner selected position) =
      some (newCorner owner selected (Corner.nextPosition position)) := by
  have followed := successor_newCorner checked selected (Corner.nextPosition position)
  rewrite [Corner.previous_next_position] at followed
  exact (incidence checked selected).predecessor_successor _ _ followed

/-- The original stored inserted link and the positive native child word retain exactly the same occurrences.

The stored successor word is zero, two, one. Only its two trailing
occurrences are exchanged; no directed path or winding is reversed by
this finite permutation.
-/
theorem newOrder_permutation (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) :
    List.Perm (newOrder owner selected).corners
      (([0, 1, 2] : List (Fin 3)).map (newCorner owner selected)) := by
  change List.Perm [newCorner owner selected 0, newCorner owner selected 2, newCorner owner selected 1]
    [newCorner owner selected 0, newCorner owner selected 1, newCorner owner selected 2]
  exact .cons _ (.swap _ _ [])

end Purelib.Topology.Surface.Triangulation.Insertion

end
