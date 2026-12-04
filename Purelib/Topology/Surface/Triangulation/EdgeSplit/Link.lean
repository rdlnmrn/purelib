module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Gluing
public import Purelib.Topology.Surface.Triangulation.Corners
public import Purelib.Topology.Surface.Triangulation.Insertion.Link
import Purelib.Data.List.Chain
import Purelib.Data.List.Nodup
import Purelib.Data.List.Flatten
import Purelib.Data.List.GetD
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Actual vertex stars after boundary edge subdivision

The opposite original corner has its ordered two-sector refinement. All other
original corners remain singleton fibers. The appended vertex has an actual
two-corner boundary path through the new radial pair, ending on the two halves
of the same original selected boundary cell.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex newVertex oldVertex_ne_newVertex oldVertex_injective)
open Purelib.Data.List
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- Every original outgoing occurrence retains its exact injected original vertex. -/
theorem edgeCorner_vertex (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) : (edgeCorner checked selected original).vertex = oldVertex original.vertex := by
  by_cases splitEdge : original = checked.corner (.boundary selected)
  · rewrite [splitEdge, edgeCorner_source]
    rfl
  · exact congrArg Stokes.OrientedEdge.start (edgeCorner_edge checked selected original splitEdge)

/-- The first original refined occurrence differs only at the selected face's opposite original corner. -/
@[expose] def firstCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) : Corner (ofBoundary checked selected) :=
  if original = (checked.corner (.boundary selected)).previous then radialCorner checked selected true
  else edgeCorner checked selected original

/-- The first actual refined occurrence retains its same original vertex. -/
theorem firstCorner_vertex (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) : (firstCorner checked selected original).vertex = oldVertex original.vertex := by
  dsimp only [firstCorner]
  split
  · rename_i splitCorner
    rewrite [splitCorner]
    rfl
  · exact edgeCorner_vertex checked selected original

/-- Every original corner keeps its actual ordered one- or two-corner refinement fiber. -/
@[expose] def cornerFiber (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) : List (Corner (ofBoundary checked selected)) :=
  if original = (checked.corner (.boundary selected)).previous then
    [firstCorner checked selected original, edgeCorner checked selected original]
  else [edgeCorner checked selected original]

/-- The two new-point corner occurrences form their actual boundary path order. -/
@[expose] def newOrder (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    LinkOrder (ofBoundary checked selected) :=
  .path [radialCorner checked selected false, secondHalfCorner checked selected]

/-- Every actual radial mate reads the opposite orientation of its same appended cell. -/
theorem mate_radialCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (reversed : Bool) :
    (incidence checked selected).mate (radialCorner checked selected reversed) =
      some (radialCorner checked selected (!reversed)) := by
  unfold Incidence.mate OccurrenceIncidence.mate
  have hslot : (incidence checked selected).toOccurrenceIncidence.slot (radialCorner checked selected reversed) =
      slotOfCorner checked selected (radialCorner checked selected reversed) :=
    incidence_slot checked selected _
  rewrite [hslot, slotOfCorner_radialCorner]
  change some ((incidence checked selected).corner (radialSlot checked selected (!reversed))) = _
  rewrite [incidence_corner, cornerOfSlot_radialSlot]
  rfl

/-- The first actual new-point corner crosses the radial pair to the second boundary-half occurrence. -/
theorem successor_newCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    (incidence checked selected).successor (radialCorner checked selected false) =
      some (secondHalfCorner checked selected) := by
  change Option.map Corner.next ((incidence checked selected).mate (radialCorner checked selected false)) = _
  rewrite [mate_radialCorner]
  rfl

/-- The actual new boundary path begins on the first half of the selected original boundary cell. -/
theorem predecessor_newCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    (incidence checked selected).predecessor (radialCorner checked selected false) = none := by
  unfold Incidence.predecessor OccurrenceIncidence.predecessor OccurrenceIncidence.mate
  have hslot : (incidence checked selected).toOccurrenceIncidence.slot
      (radialCorner checked selected false).previous =
        slotOfCorner checked selected (radialCorner checked selected false).previous :=
    incidence_slot checked selected _
  rewrite [hslot]
  change (none : Option (Corner (ofBoundary checked selected))) = none
  rfl

/-- The actual new boundary path ends on the second half of the same selected original cell. -/
theorem successor_secondHalf (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    (incidence checked selected).successor (secondHalfCorner checked selected) = none := by
  unfold Incidence.successor OccurrenceIncidence.successor OccurrenceIncidence.mate
  have hslot : (incidence checked selected).toOccurrenceIncidence.slot (secondHalfCorner checked selected) =
      slotOfCorner checked selected (secondHalfCorner checked selected) :=
    incidence_slot checked selected _
  rewrite [hslot, slotOfCorner_secondHalf]
  rfl

/-- The actual opposite old vertex is the new radial pair's reversed corner endpoint. -/
theorem radialCorner_true_vertex (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    (radialCorner checked selected true).vertex = oldVertex (checked.corner (.boundary selected)).previous.vertex := rfl

/-- The radial pair's forward corner reads the same appended boundary vertex. -/
theorem radialCorner_false_vertex (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    (radialCorner checked selected false).vertex = newVertex vertexCount := rfl

/-- The second boundary-half corner reads that same appended boundary vertex. -/
theorem secondHalfCorner_vertex (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    (secondHalfCorner checked selected).vertex = newVertex vertexCount := rfl

/-- The actual two-corner boundary path is exhaustive, unique and follows the retained radial and half-cell gluing. -/
theorem newLink (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    VertexLink (incidence checked selected) (newVertex vertexCount) (newOrder checked selected) := by
  apply VertexLink.ofChain
  · intro empty
    cases empty
  · apply List.pairwise_cons.mpr
    refine ⟨?_, Nodup.nodup_singleton _⟩
    intro corner member same
    cases member with
    | head =>
        have values := congrArg (fun corner => corner.face.val) same
        change (0 : Nat) = 1 at values
        exact Nat.zero_ne_one values
    | tail _ impossible => nomatch impossible
  · intro index
    have positions := (by decide : ∀ position : Fin 2, position = 0 ∨ position = 1) index
    rcases positions with first | second
    · cases first
      exact radialCorner_false_vertex checked selected
    · cases second
      exact secondHalfCorner_vertex checked selected
  · intro index incident
    let corner := Corner.ofCode (ofBoundary checked selected) index
    rcases corner_cases checked selected corner with ⟨original, same⟩ | ⟨reversed, same⟩ | same
    · have retained := (congrArg Corner.vertex same).symm.trans incident
      rewrite [edgeCorner_vertex] at retained
      exact False.elim (oldVertex_ne_newVertex original.vertex retained)
    · cases reversed
      · change corner ∈ _
        rewrite [same]
        exact .head _
      · have retained := (congrArg Corner.vertex same).symm.trans incident
        rewrite [radialCorner_true_vertex] at retained
        exact False.elim (oldVertex_ne_newVertex _ retained)
    · change corner ∈ _
      rewrite [same]
      exact .tail _ (.head _)
  · exact .cons_cons (successor_newCorner checked selected) (.singleton _)
  · change (incidence checked selected).predecessor (radialCorner checked selected false) = none ∧
      (incidence checked selected).successor (secondHalfCorner checked selected) = none
    exact ⟨predecessor_newCorner checked selected, successor_secondHalf checked selected⟩

/-- The selected original first endpoint reads its same first-half corner. -/
theorem firstCorner_source (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    firstCorner checked selected (checked.corner (.boundary selected)) =
      edgeCorner checked selected (checked.corner (.boundary selected)) := by
  dsimp only [firstCorner]
  have different : checked.corner (.boundary selected) ≠ (checked.corner (.boundary selected)).previous := by
    intro same
    exact (Corner.previous_position_ne _).1 (congrArg Corner.position same).symm
  rewrite [ite_eq_right different]
  rfl

/-- The original second endpoint reads its same second-child corner. -/
theorem firstCorner_next_source (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    firstCorner checked selected (checked.corner (.boundary selected)).next =
      edgeCorner checked selected (checked.corner (.boundary selected)).next := by
  dsimp only [firstCorner]
  have different : (checked.corner (.boundary selected)).next ≠ (checked.corner (.boundary selected)).previous := by
    intro same
    exact (Corner.previous_position_ne _).2 (congrArg Corner.position same).symm
  rewrite [ite_eq_right different]
  rfl

/-- The opposite original vertex's first refined occurrence is the reversed radial corner. -/
theorem firstCorner_previous_source (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    firstCorner checked selected (checked.corner (.boundary selected)).previous =
      radialCorner checked selected true := by
  dsimp only [firstCorner]
  rewrite [ite_eq_left rfl]
  rfl

/-- The first endpoint retains its actual singleton first-child occurrence. -/
theorem cornerFiber_source (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    cornerFiber checked selected (checked.corner (.boundary selected)) = [⟨childFace 0, 0⟩] := by
  unfold cornerFiber
  rewrite [ite_eq_right (fun same => (Corner.previous_position_ne _).1 (congrArg Corner.position same).symm),
    edgeCorner_source]
  rfl

/-- The second endpoint retains its actual singleton second-child occurrence. -/
theorem cornerFiber_next (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    cornerFiber checked selected (checked.corner (.boundary selected)).next = [⟨childFace 1, 1⟩] := by
  unfold cornerFiber
  rewrite [ite_eq_right (fun same => (Corner.previous_position_ne _).2 (congrArg Corner.position same).symm),
    edgeCorner_next]
  rfl

/-- The opposite original corner retains its two actual target occurrences in the original link order. -/
theorem cornerFiber_previous (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    cornerFiber checked selected (checked.corner (.boundary selected)).previous =
      [⟨childFace 1, 2⟩, ⟨childFace 0, 2⟩] := by
  unfold cornerFiber
  rewrite [ite_eq_left rfl, firstCorner_previous_source, edgeCorner_previous]
  rfl

/-- The actual inherited old sectors and appended boundary star partition the same two nominal child-face banks. -/
theorem child_corners_partition (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    List.Perm
      (((Corner.faceEnumeration owner (checked.corner (.boundary selected)).face).flatMap
        (cornerFiber checked selected)) ++ (newOrder checked selected).corners)
      (([childFace 0, childFace 1] : List (Fin (faceCount + 2))).flatMap
        (Corner.faceEnumeration (ofBoundary checked selected))) := by
  have rotated := Permutation.append_right (newOrder checked selected).corners
    (Permutation.flatMap (cornerFiber checked selected)
      (Corner.faceEnumeration_cycle (checked.corner (.boundary selected))))
  apply rotated.trans
  change List.Perm
    ((cornerFiber checked selected (checked.corner (.boundary selected)) ++
      (cornerFiber checked selected (checked.corner (.boundary selected)).next ++
        (cornerFiber checked selected (checked.corner (.boundary selected)).previous ++ []))) ++
      [⟨childFace 0, 1⟩, ⟨childFace 1, 0⟩]) _
  rewrite [cornerFiber_source, cornerFiber_next, cornerFiber_previous]
  let occurrence (face : Fin 2) (position : Fin 3) : Corner (ofBoundary checked selected) := ⟨childFace face, position⟩
  change List.Perm
    [occurrence 0 0, occurrence 1 1, occurrence 1 2, occurrence 0 2, occurrence 0 1, occurrence 1 0]
    [occurrence 0 0, occurrence 0 1, occurrence 0 2, occurrence 1 0, occurrence 1 1, occurrence 1 2]
  apply List.Perm.cons
  refine .trans (Permutation.symm (Permutation.move_head (occurrence 0 1)
    [occurrence 1 1, occurrence 1 2, occurrence 0 2] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence 0 2)
    [occurrence 1 1, occurrence 1 2] _)) (.cons _ ?_)
  refine .trans (Permutation.symm (Permutation.move_head (occurrence 1 0)
    [occurrence 1 1, occurrence 1 2] _)) (.cons _ ?_)
  exact Permutation.refl _

/-- Original outgoing mates execute their same original cell cache through its actual target injection. -/
theorem mate_edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) :
    (incidence checked selected).mate (edgeCorner checked selected original) =
      (checked.mate original).map (edgeCorner checked selected) := by
  unfold Incidence.mate OccurrenceIncidence.mate
  have hslot : (incidence checked selected).toOccurrenceIncidence.slot (edgeCorner checked selected original) =
      slotOfCorner checked selected (edgeCorner checked selected original) :=
    incidence_slot checked selected _
  rewrite [hslot, slotOfCorner_edgeCorner]
  have hparent : checked.toOccurrenceIncidence.slot original = checked.slot original := rfl
  rewrite [hparent]
  cases parent : checked.slot original with
  | boundary index =>
      dsimp only [oldSlot]
      by_cases replaced : index = selected
      · rewrite [dite_eq_left replaced]
        rfl
      · rewrite [dite_eq_right replaced]
        rfl
  | interior index reversed =>
      change some ((incidence checked selected).corner (oldSlot checked selected (.interior index (!reversed)))) = _
      rewrite [incidence_corner, cornerOfSlot_oldSlot]
      rfl

/-- The same original selected boundary corner has no outgoing mate. -/
theorem mate_source (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    checked.mate (checked.corner (.boundary selected)) = none :=
  checked.mate_of_boundary _ selected (checked.slot_corner _)

/-- Advancing a retained edge other than the split boundary edge reaches the next original fiber's first corner. -/
theorem edgeCorner_next_of_ne (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (different : original ≠ checked.corner (.boundary selected)) :
    (edgeCorner checked selected original).next = firstCorner checked selected original.next := by
  let source := checked.corner (.boundary selected)
  by_cases replaced : original.face = source.face
  · rcases Corner.cyclic_positions source.position original.position with first | next | previous
    · exact False.elim (different (Corner.ext replaced first))
    · have same : original = source.next := Corner.ext replaced next
      have cycled : source.next.next = source.previous := Corner.ext rfl (Corner.next_next_position source.position)
      rewrite [same, edgeCorner_next, cycled, firstCorner_previous_source]
      rfl
    · have same : original = source.previous := Corner.ext replaced previous
      rewrite [same, edgeCorner_previous, Corner.next_previous, firstCorner_source, edgeCorner_source]
      rfl
  · have nextDifferent : original.next ≠ source.previous := by
      intro same
      have faces := congrArg (fun corner : Corner owner => corner.face) same
      exact replaced faces
    dsimp only [firstCorner]
    rewrite [ite_eq_right nextDifferent, edgeCorner_unchanged checked selected original replaced,
      edgeCorner_unchanged checked selected original.next replaced]
    rfl

/-- Every fiber's final corner retains the original outgoing successor through the next fiber's first corner. -/
theorem successor_edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) :
    (incidence checked selected).successor (edgeCorner checked selected original) =
      (checked.successor original).map (firstCorner checked selected) := by
  change Option.map Corner.next ((incidence checked selected).mate (edgeCorner checked selected original)) =
    Option.map (firstCorner checked selected) (Option.map Corner.next (checked.mate original))
  rewrite [mate_edgeCorner]
  cases matched : checked.mate original with
  | none => rfl
  | some paired =>
      have different : paired ≠ checked.corner (.boundary selected) := by
        intro same
        have returned := checked.mate_twice original paired matched
        rewrite [same, mate_source] at returned
        nomatch returned
      exact congrArg Option.some (edgeCorner_next_of_ne checked selected paired different)

/-- The two actual refined opposite-corner sectors meet through the new radial pair in their retained link order. -/
theorem successor_firstCorner_of_split (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    (incidence checked selected).successor
      (firstCorner checked selected (checked.corner (.boundary selected)).previous) =
        some (edgeCorner checked selected (checked.corner (.boundary selected)).previous) := by
  rewrite [firstCorner_previous_source, edgeCorner_previous]
  change Option.map Corner.next ((incidence checked selected).mate (radialCorner checked selected true)) = _
  rewrite [mate_radialCorner]
  rfl

/-- A first refined corner with an unchanged incoming edge retains its exact previous original occurrence. -/
theorem firstCorner_previous_of_ne (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (different : original.previous ≠ checked.corner (.boundary selected)) :
    (firstCorner checked selected original).previous = edgeCorner checked selected original.previous := by
  let source := checked.corner (.boundary selected)
  by_cases replaced : original.face = source.face
  · rcases Corner.cyclic_positions source.position original.position with first | next | previous
    · have same : original = source := Corner.ext replaced first
      rewrite [same, firstCorner_source, edgeCorner_source, edgeCorner_previous]
      rfl
    · have same : original = source.next := Corner.ext replaced next
      exact False.elim (different ((congrArg Corner.previous same).trans (Corner.previous_next source)))
    · have same : original = source.previous := Corner.ext replaced previous
      have cycled : source.previous.previous = source.next :=
        Corner.ext rfl (Corner.previous_previous_position source.position)
      rewrite [same, firstCorner_previous_source, cycled, edgeCorner_next]
      rfl
  · have notSplit : original ≠ source.previous := by
      intro same
      have faces := congrArg (fun corner : Corner owner => corner.face) same
      exact replaced faces
    dsimp only [firstCorner]
    rewrite [ite_eq_right notSplit, edgeCorner_unchanged checked selected original replaced,
      edgeCorner_unchanged checked selected original.previous replaced]
    rfl

/-- Every original fiber's first corner retains the original incoming predecessor through its same original cache. -/
theorem predecessor_firstCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) :
    (incidence checked selected).predecessor (firstCorner checked selected original) =
      (checked.predecessor original).map (edgeCorner checked selected) := by
  by_cases splitIncoming : original.previous = checked.corner (.boundary selected)
  · have same : original = (checked.corner (.boundary selected)).next :=
      (Corner.next_previous original).symm.trans (congrArg Corner.next splitIncoming)
    rewrite [same, firstCorner_next_source, edgeCorner_next]
    change (incidence checked selected).mate _ = Option.map (edgeCorner checked selected) (checked.mate _)
    rewrite [Corner.previous_next, mate_source]
    change (incidence checked selected).mate (secondHalfCorner checked selected) = none
    exact (incidence checked selected).mate_of_boundary _ (halfIndex checked selected 1) (by
      rewrite [incidence_slot, slotOfCorner_secondHalf]
      rfl)
  · unfold Incidence.predecessor OccurrenceIncidence.predecessor
    rewrite [firstCorner_previous_of_ne checked selected original splitIncoming]
    exact mate_edgeCorner checked selected original.previous

/-- No retained original outgoing occurrence is identified with either new radial occurrence. -/
theorem edgeCorner_ne_radialCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (reversed : Bool) :
    edgeCorner checked selected original ≠ radialCorner checked selected reversed := by
  intro same
  have slots := congrArg (slotOfCorner checked selected) same
  rewrite [slotOfCorner_edgeCorner, slotOfCorner_radialCorner] at slots
  exact oldSlot_ne_radialSlot checked selected (checked.slot original) reversed slots

/-- Recover the same original corner parent of each old-vertex occurrence from its actual original slot route. -/
@[expose] def originalCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (corner : Corner (ofBoundary checked selected)) : Option (Corner owner) :=
  if corner = radialCorner checked selected true then some (checked.corner (.boundary selected)).previous
  else (originalSlot checked selected (slotOfCorner checked selected corner)).map checked.corner

/-- Every retained outgoing occurrence reads back its exact same original corner parent. -/
theorem originalCorner_edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) :
    originalCorner checked selected (edgeCorner checked selected original) = some original := by
  dsimp only [originalCorner]
  rewrite [ite_eq_right (edgeCorner_ne_radialCorner checked selected original true), slotOfCorner_edgeCorner,
    originalSlot_oldSlot]
  change some (checked.corner (checked.slot original)) = some original
  rewrite [checked.corner_slot]
  rfl

/-- Every original fiber's first occurrence reads the same exact original corner parent. -/
theorem originalCorner_firstCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) :
    originalCorner checked selected (firstCorner checked selected original) = some original := by
  dsimp only [firstCorner]
  split
  · rename_i splitCorner
    dsimp only [originalCorner]
    rewrite [ite_eq_left rfl, splitCorner]
    rfl
  · exact originalCorner_edgeCorner checked selected original

/-- Every member of an original refinement fiber retains that same exact original corner parent. -/
theorem originalCorner_of_fiber (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (corner : Corner (ofBoundary checked selected))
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
theorem cornerFiber_disjoint (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (first second : Corner owner) (different : first ≠ second) (corner : Corner (ofBoundary checked selected))
    (firstMember : corner ∈ cornerFiber checked selected first) : corner ∉ cornerFiber checked selected second := by
  intro secondMember
  exact different (Option.some.inj ((originalCorner_of_fiber checked selected first corner firstMember).symm.trans
    (originalCorner_of_fiber checked selected second corner secondMember)))

/-- Every actual one- or two-corner refinement fiber contains distinct occurrences. -/
theorem cornerFiber_unique (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) : (cornerFiber checked selected original).Nodup := by
  unfold cornerFiber
  split
  · rename_i splitCorner
    apply List.pairwise_cons.mpr
    refine ⟨?_, Nodup.nodup_singleton _⟩
    intro corner member same
    cases member with
    | head =>
        rewrite [splitCorner, firstCorner_previous_source, edgeCorner_previous] at same
        have values := congrArg (fun corner => corner.face.val) same
        change (1 : Nat) = 0 at values
        exact (by decide : (1 : Nat) ≠ 0) values
    | tail _ impossible => nomatch impossible
  · exact Nodup.nodup_singleton _

/-- Expanding a duplicate-free original corner word preserves every actual occurrence exactly once. -/
theorem cornerFiber_flatMap_unique (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (values : List (Corner owner)) (unique : values.Nodup) : (values.flatMap (cornerFiber checked selected)).Nodup :=
  Nodup.flatMap (cornerFiber checked selected) unique
    (fun original _ => cornerFiber_unique checked selected original)
    (fun first _ second _ different corner member =>
      cornerFiber_disjoint checked selected first second different corner member)

/-- Each retained original fiber reads its same actual first refined corner. -/
theorem cornerFiber_head (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) :
    (cornerFiber checked selected original).head? = some (firstCorner checked selected original) := by
  unfold cornerFiber
  split
  · rfl
  · rename_i unchanged
    dsimp only [firstCorner]
    rewrite [ite_eq_right unchanged]
    rfl

/-- Each retained original fiber reads its same final outgoing corner for every retained fallback. -/
theorem cornerFiber_last (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (fallback : Corner (ofBoundary checked selected)) :
    (cornerFiber checked selected original).getLastD fallback = edgeCorner checked selected original := by
  unfold cornerFiber
  split <;> rfl

/-- Every actual original refinement fiber follows the derived enlarged successor relation. -/
theorem cornerFiber_chain (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) :
    (cornerFiber checked selected original).IsChain (fun first next =>
      (incidence checked selected).successor first = some next) := by
  unfold cornerFiber
  split
  · rename_i splitCorner
    rewrite [splitCorner]
    exact .cons_cons (successor_firstCorner_of_split checked selected) (.singleton _)
  · exact .singleton _

/-- Expanding a linked original corner word follows the same retained original steps across adjacent fibers. -/
theorem cornerFiber_flatMap_chain (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (values : List (Corner owner))
    (chain : values.IsChain (fun first next => checked.successor first = some next)) :
    (values.flatMap (cornerFiber checked selected)).IsChain (fun first next =>
      (incidence checked selected).successor first = some next) :=
  Chain.flatMap (cornerFiber checked selected) (firstCorner checked selected) (edgeCorner checked selected)
    (cornerFiber_head checked selected) (cornerFiber_last checked selected) (cornerFiber_chain checked selected)
    (fun first next step => by
      rewrite [successor_edgeCorner, step]
      rfl) values chain

/-- Each original outgoing occurrence belongs to its same retained refinement fiber. -/
theorem edgeCorner_mem_fiber (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) : edgeCorner checked selected original ∈ cornerFiber checked selected original := by
  unfold cornerFiber
  split
  · exact .tail _ (.head _)
  · exact .head _

/-- Every actual original refinement entry reads its same injected original vertex. -/
theorem cornerFiber_vertex (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (corner : Corner (ofBoundary checked selected))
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

/-- Every enlarged corner belongs to its exact original fiber or one of the two new boundary-point occurrences. -/
theorem cornerFiber_cases (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (corner : Corner (ofBoundary checked selected)) :
    (∃ original : Corner owner, corner ∈ cornerFiber checked selected original) ∨
      corner = radialCorner checked selected false ∨ corner = secondHalfCorner checked selected := by
  rcases corner_cases checked selected corner with ⟨original, same⟩ | ⟨reversed, same⟩ | same
  · apply Or.inl
    refine ⟨original, ?_⟩
    rewrite [same]
    exact edgeCorner_mem_fiber checked selected original
  · cases reversed
    · exact .inr (.inl same)
    · apply Or.inl
      refine ⟨(checked.corner (.boundary selected)).previous, ?_⟩
      unfold cornerFiber
      rewrite [ite_eq_left rfl, firstCorner_previous_source, same]
      exact .head _
  · exact .inr (.inr same)

/-- Expanding a nonempty original word reads its actual first refined corner. -/
theorem cornerFiber_flatMap_head (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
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
theorem cornerFiber_flatMap_last (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (first : Corner owner)
    (remaining : List (Corner owner)) (fallback : Corner (ofBoundary checked selected)) :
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
@[expose] def oldOrder (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : LinkOrder owner) :
    LinkOrder (ofBoundary checked selected) :=
  ⟨original.closed, original.corners.flatMap (cornerFiber checked selected)⟩

/-- The expanded original vertex order retains its same actual cycle closure or boundary-path endpoints. -/
theorem oldOrder_endpoints (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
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
theorem oldLink (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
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
    let corner := Corner.ofCode (ofBoundary checked selected) index
    rcases cornerFiber_cases checked selected corner with ⟨original, member⟩ | same | same
    · have sourceVertex : original.vertex = vertex := oldVertex_injective _ _
        ((cornerFiber_vertex checked selected original corner member).symm.trans incident)
      have originalCovered := link.covered original.code
      unfold LinkOrder.Covered at originalCovered
      rewrite [Corner.ofCode_code] at originalCovered
      exact Flatten.mem_flatMap.mpr ⟨original, originalCovered sourceVertex, member⟩
    · have appended := radialCorner_false_vertex checked selected
      rewrite [← same] at appended
      exact False.elim (oldVertex_ne_newVertex vertex (incident.symm.trans appended))
    · have appended := secondHalfCorner_vertex checked selected
      rewrite [← same] at appended
      exact False.elim (oldVertex_ne_newVertex vertex (incident.symm.trans appended))
  · exact cornerFiber_flatMap_chain checked selected order.corners link.chain
  · exact oldOrder_endpoints checked selected vertex order link

/-- Cache all actual enlarged orders once, retaining each exact original order and its same closed/path convention. -/
@[expose] def orders (checked : Incidence sourceGluing) (original : VectorData (LinkOrder owner) vertexCount)
    (selected : Fin owner.boundary.length) : VectorData (LinkOrder (ofBoundary checked selected)) (vertexCount + 1) :=
  vectorOfFn (fun vertex => if old : vertex.val < vertexCount then
    oldOrder checked selected (original ⟨vertex.val, old⟩) else newOrder checked selected)

/-- Every retained original vertex executes the actual refinement of its same cached original order. -/
theorem orders_oldVertex (checked : Incidence sourceGluing) (original : VectorData (LinkOrder owner) vertexCount)
    (selected : Fin owner.boundary.length) (vertex : Fin vertexCount) :
    orders checked original selected (oldVertex vertex) = oldOrder checked selected (original vertex) := by
  unfold orders
  rewrite [vectorOfFn_apply, dite_eq_left (show (oldVertex vertex).val < vertexCount from vertex.isLt)]
  rfl

/-- The new boundary point executes its same retained two-corner path. -/
theorem orders_newVertex (checked : Incidence sourceGluing) (original : VectorData (LinkOrder owner) vertexCount)
    (selected : Fin owner.boundary.length) :
    orders checked original selected (newVertex vertexCount) = newOrder checked selected := by
  unfold orders
  rewrite [vectorOfFn_apply,
    dite_eq_right (show ¬ (newVertex vertexCount).val < vertexCount from Nat.lt_irrefl vertexCount)]
  rfl

/-- Boundary subdivision constructs a complete enlarged surface from the same original incidence and order caches. -/
theorem manifold {original : VectorData (LinkOrder owner) vertexCount} (surface : Manifold sourceGluing original)
    (selected : Fin owner.boundary.length) :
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
    (surface : Manifold sourceGluing original) (selected : Fin owner.boundary.length) :
    Manifold.prepare (gluing surface.incidence selected) (orders surface.incidence original selected) =
      .surface (manifold surface selected) :=
  Manifold.prepare_of_manifold (manifold surface selected)

end Purelib.Topology.Surface.Triangulation.EdgeSplit
