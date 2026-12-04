module

public import Purelib.Topology.Surface.Triangulation.Link.Word
public import Purelib.Topology.Surface.Triangulation.Preparation
public import Purelib.Topology.Surface.Word.VertexRotation
import Purelib.Topology.Chain.PathBoundary
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Finite contractions across original dual vertex cells

A schedule contracts an actual ordered original-cell boundary to the empty
word. Its steps cancel a retained route/reverse pair or cross a proper arc of
an exhaustive original closed vertex star. It contains no metric or winding
observations and asserts no arbitrary contractibility or embedded disk theorem.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Contraction

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.SignedWord (SignedGenerator)
open Purelib.Topology.Surface.Word.Vertices
open Purelib.Topology.Surface.Sewing.PolygonSewing
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn_apply)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

/-- Read the actual closed original dual-cell boundary with its retained original orientation. -/
@[expose] def starWord (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool) :
    List (SignedGenerator owner.internalEdges.length) :=
  let original := ((surface.links vertex).closedPath closed).word
  if reversed then original else SignedWord.reverse original

/-- A positive original star contains precisely the signed cells whose opposite cached source vertex is its center. -/
theorem starWord_mem (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (letter : SignedGenerator owner.internalEdges.length) :
    letter ∈ starWord surface vertex closed false ↔
      (surface.incidence.corner (.interior letter.index (!letter.reversed))).vertex = vertex := by
  have original := ((surface.links vertex).closedPath closed).word_mem_iff letter.inverse
  constructor
  · intro member
    have source := original.mp ((SignedWord.mem_reverse letter _).mp member)
    rewrite [(surface.links vertex).closedPath_sources closed] at source
    exact (surface.links vertex).member_vertex _ source
  · intro incident
    have member := (surface.links vertex).covered
      (surface.incidence.corner (.interior letter.index (!letter.reversed))).code (by
        exact (congrArg Corner.vertex (Corner.ofCode_code _)).trans incident)
    rewrite [Corner.ofCode_code] at member
    have source := member
    rewrite [← (surface.links vertex).closedPath_sources closed] at source
    exact (SignedWord.mem_reverse letter _).mpr (original.mpr source)

/-- Every original positive closed star retains each of its signed original cell occurrences exactly once. -/
theorem starWord_nodup (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) : (starWord surface vertex closed false).Nodup := by
  apply SignedWord.reverse_nodup
  apply Incidence.Path.word_nodup
  rewrite [(surface.links vertex).closedPath_sources closed]
  exact (surface.links vertex).unique

/-- Locate a retained original internal cell occurrence in its exhaustive closed star, preserving its path pieces. -/
@[expose] def starOccurrence (surface : Manifold gluing orders)
    (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (closed : (orders (surface.incidence.corner (.interior cell reversed)).vertex).closed = true) :
    Selection.SignedGenerator.Occurrence (⟨cell, !reversed⟩ : SignedGenerator owner.internalEdges.length)
      (starWord surface (surface.incidence.corner (.interior cell reversed)).vertex closed false) := by
  let corner := surface.incidence.corner (.interior cell reversed)
  let link := surface.links corner.vertex
  have member : corner ∈ (orders corner.vertex).corners := by
    have retained := link.covered corner.code (congrArg Corner.vertex (Corner.ofCode_code corner))
    rewrite [Corner.ofCode_code] at retained
    exact retained
  let cut := (link.closedPath closed).cutAtSource corner (by
    rewrite [link.closedPath_sources closed]
    exact member)
  have slots := (surface.incidence.slot_corner (.interior cut.crossing.cell cut.crossing.reversed)).symm.trans
    ((congrArg surface.incidence.slot cut.crossing.source_eq).trans
      (surface.incidence.slot_corner (.interior cell reversed)))
  have entries := Slot.interior.inj slots
  let forward : Selection.SignedGenerator.Occurrence
      (⟨cell, reversed⟩ : SignedGenerator owner.internalEdges.length) (link.closedPath closed).word :=
    { before := cut.before.word
      after := cut.after.word
      equation := by
        have retained := (congrArg Incidence.Path.word cut.original_eq).trans
          (cut.before.word_append (.cons cut.crossing cut.after))
        rewrite [Incidence.Path.word_cons, entries.1, entries.2] at retained
        exact retained }
  exact forward.reverse

/-- Retain the exact original dual-edge bank and actual first-corner face in the existing finite word realization. -/
@[expose] def starView (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool) :
    Vertices.WordVertexRealization (starWord surface vertex closed reversed) faceCount where
  edges := surface.incidence.dualEdge
  anchor := (surface.links vertex).first.face
  closed := by
    cases reversed
    · exact WordVertexPath.congr
        (WordVertexPath.reverse ((surface.links vertex).closedPath closed).word_path)
        (fun letter _ => (vectorOfFn_apply surface.incidence.dualEdge letter.index).symm)
    · exact WordVertexPath.congr ((surface.links vertex).closedPath closed).word_path
        (fun letter _ => (vectorOfFn_apply surface.incidence.dualEdge letter.index).symm)

/-- Rotate the same exhaustive original star while retaining its exact original dual-edge reading function. -/
@[expose] def rotatedStar (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool)
    {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word) :
    Vertices.WordVertexRealization word faceCount :=
  VertexRotation.WordVertexRealization.rotate (starView surface vertex closed reversed) rotation

/-- A rotated star retains the same pointwise original dual-edge readings. -/
theorem rotatedStar_edge (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool)
    {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word)
    (cell : Fin owner.internalEdges.length) :
    (rotatedStar surface vertex closed reversed rotation).edges cell = surface.incidence.dualEdge cell :=
  vectorOfFn_apply surface.incidence.dualEdge cell

/-- The rotated original star is closed in the unchanged original incidence edge bank. -/
theorem rotatedStar_path (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool)
    {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word) :
    WordVertexPath.Path surface.incidence.dualEdge word
      (rotatedStar surface vertex closed reversed rotation).anchor
      (rotatedStar surface vertex closed reversed rotation).anchor :=
  WordVertexPath.congr (rotatedStar surface vertex closed reversed rotation).closed
    (fun letter _ => rotatedStar_edge surface vertex closed reversed rotation letter.index)

/-- The retained rotation pieces follow their actual original face endpoints in the unchanged incidence bank. -/
theorem rotation_paths (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool)
    {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word) :
    WordVertexPath.Path surface.incidence.dualEdge rotation.first (surface.links vertex).first.face
        (rotatedStar surface vertex closed reversed rotation).anchor ∧
      WordVertexPath.Path surface.incidence.dualEdge rotation.last
        (rotatedStar surface vertex closed reversed rotation).anchor (surface.links vertex).first.face := by
  have paths := WordVertexPath.split rotation.first rotation.last
    (WordVertexPath.castWord rotation.source_eq (starView surface vertex closed reversed).closed)
  exact ⟨WordVertexPath.congr paths.1 (fun letter _ => vectorOfFn_apply surface.incidence.dualEdge letter.index),
    WordVertexPath.congr paths.2 (fun letter _ => vectorOfFn_apply surface.incidence.dualEdge letter.index)⟩

/-- Read the actual original-prefix endpoint of the selected star arc in its same retained dual-edge bank. -/
@[expose] def arcLast (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool)
    (old new : List (SignedGenerator owner.internalEdges.length))
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) (old ++ SignedWord.reverse new)) :
    Fin faceCount :=
  WordVertexPath.endpoint surface.incidence.dualEdge old (rotatedStar surface vertex closed reversed rotation).anchor

/-- Both complementary original star arcs have the same actual retained initial and final face indices. -/
theorem arc_paths (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool)
    (old new : List (SignedGenerator owner.internalEdges.length))
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) (old ++ SignedWord.reverse new)) :
    WordVertexPath.Path surface.incidence.dualEdge old
        (rotatedStar surface vertex closed reversed rotation).anchor
        (arcLast surface vertex closed reversed old new rotation) ∧
      WordVertexPath.Path surface.incidence.dualEdge new
        (rotatedStar surface vertex closed reversed rotation).anchor
        (arcLast surface vertex closed reversed old new rotation) := by
  have paths := WordVertexPath.split old (SignedWord.reverse new)
    (rotatedStar_path surface vertex closed reversed rotation)
  exact ⟨paths.1, WordVertexPath.castWord (SignedWord.reverse_reverse new) (WordVertexPath.reverse paths.2)⟩

end Purelib.Topology.Surface.Triangulation.Contraction

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.SignedWord (SignedGenerator)
open Purelib.Topology.Surface.Word.Vertices
open Purelib.Topology.Surface.Sewing.PolygonSewing
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

set_option genInjectivity false in
/-- A finite cellular contraction retains each actual original boundary stage and crossed original vertex cell.

This is a sequence of local original-cell moves with typed boundary contexts,
not a metric filling or a presentation by desired angle sums. The terminal
boundary is literally empty. Proper arc moves retain nonempty complementary
pieces of the same original exhaustive closed link; whole cells have their
separate terminal constructor.
-/
inductive Contraction (surface : Manifold gluing orders) :
    List (SignedGenerator owner.internalEdges.length) → Fin faceCount → Type where
  /-- The literal empty boundary contracts without crossing an original cell. -/
  | empty (base : Fin faceCount) : Contraction surface [] base
  /-- The actual rotated closed original star contracts across that same oriented vertex cell. -/
  | cell (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) (reversed : Bool)
      {word : List (SignedGenerator owner.internalEdges.length)}
      (rotation : Selection.WordRotation (Contraction.starWord surface vertex closed reversed) word) :
      Contraction surface word (Contraction.rotatedStar surface vertex closed reversed rotation).anchor
  /-- Cancel an actual original route and its exact reverse inside its retained endpoint-indexed boundary context. -/
  | cancel {base first last : Fin faceCount} (before route after : List (SignedGenerator owner.internalEdges.length))
      (enter : WordVertexPath.Path surface.incidence.dualEdge before base first)
      (path : WordVertexPath.Path surface.incidence.dualEdge route first last)
      (leave : WordVertexPath.Path surface.incidence.dualEdge after first base)
      (remaining : Contraction surface (before ++ after) base) :
      Contraction surface (before ++ (route ++ (SignedWord.reverse route ++ after))) base
  /-- Cross a proper arc of an actual original closed star, retaining its complementary arc and next boundary stage. -/
  | peel (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) (reversed : Bool)
      (old new : List (SignedGenerator owner.internalEdges.length)) (old_nonempty : old ≠ []) (new_nonempty : new ≠ [])
      (rotation : Selection.WordRotation (Contraction.starWord surface vertex closed reversed)
        (old ++ SignedWord.reverse new))
      {base : Fin faceCount} (before after : List (SignedGenerator owner.internalEdges.length))
      (enter : WordVertexPath.Path surface.incidence.dualEdge before base
        (Contraction.rotatedStar surface vertex closed reversed rotation).anchor)
      (leave : WordVertexPath.Path surface.incidence.dualEdge after
        (Contraction.arcLast surface vertex closed reversed old new rotation) base)
      (remaining : Contraction surface (before ++ (new ++ after)) base) :
      Contraction surface (before ++ (old ++ after)) base

constructive_injectivity Contraction

namespace Contraction

/-- Transport only the displayed original boundary and base indices of the same retained contraction. -/
@[expose] def cast {surface : Manifold gluing orders}
    {word otherWord : List (SignedGenerator owner.internalEdges.length)} {base otherBase : Fin faceCount}
    (word_eq : word = otherWord) (base_eq : base = otherBase) (value : Contraction surface word base) :
    Contraction surface otherWord otherBase := by
  cases word_eq
  cases base_eq
  exact value

/-- Contract any actual original route followed by its exact reversal, including the empty route. -/
@[expose] def retrace {surface : Manifold gluing orders}
    {word : List (SignedGenerator owner.internalEdges.length)} {first last : Fin faceCount}
    (path : WordVertexPath.Path surface.incidence.dualEdge word first last) :
    Contraction surface (word ++ SignedWord.reverse word) first :=
  (Contraction.cancel (surface := surface) [] word [] (.nil first) path (.nil first) (.empty first)).cast
    (congrArg (fun tail => word ++ tail) (List.append_nil (SignedWord.reverse word))) rfl

/-- Read the signed original vertex occurrences crossed by the actual finite contraction, in schedule order. -/
@[expose] def occurrences {surface : Manifold gluing orders} :
    {word : List (SignedGenerator owner.internalEdges.length)} → {base : Fin faceCount} →
      Contraction surface word base → List (Fin vertexCount × Bool)
  | _, _, .empty _ => []
  | _, _, .cell vertex _ reversed _ => [(vertex, reversed)]
  | _, _, .cancel _ _ _ _ _ _ remaining => remaining.occurrences
  | _, _, .peel vertex _ reversed _ _ _ _ _ _ _ _ _ remaining => (vertex, reversed) :: remaining.occurrences

/-- Every scheduled original vertex occurrence retains its actual exhaustive closed link. -/
theorem occurrences_closed {surface : Manifold gluing orders}
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : Contraction surface word base) (occurrence : Fin vertexCount × Bool)
    (member : occurrence ∈ value.occurrences) : (orders occurrence.1).closed = true := by
  induction value with
  | empty base => nomatch member
  | cell vertex closed reversed rotation =>
      cases member with
      | head => exact closed
      | tail _ impossible => nomatch impossible
  | cancel before route after enter path leave remaining retained => exact retained member
  | peel vertex closed reversed old new old_nonempty new_nonempty rotation before after enter leave remaining
      retained =>
      cases member with
      | head => exact closed
      | tail _ rest => exact retained rest

/-- Display-index transport preserves the same ordered signed original vertex schedule. -/
theorem cast_occurrences {surface : Manifold gluing orders}
    {word otherWord : List (SignedGenerator owner.internalEdges.length)} {base otherBase : Fin faceCount}
    (word_eq : word = otherWord) (base_eq : base = otherBase) (value : Contraction surface word base) :
    (value.cast word_eq base_eq).occurrences = value.occurrences := by
  cases word_eq
  cases base_eq
  rfl

/-- Exact original route retracing crosses no original vertex cell. -/
theorem retrace_occurrences {surface : Manifold gluing orders}
    {word : List (SignedGenerator owner.internalEdges.length)} {first last : Fin faceCount}
    (path : WordVertexPath.Path surface.incidence.dualEdge word first last) :
    (retrace (surface := surface) path).occurrences = [] := cast_occurrences _ _ _

/-- Every contraction's original signed boundary follows its actual original dual-edge endpoints back to its base. -/
theorem path {surface : Manifold gluing orders} {word : List (SignedGenerator owner.internalEdges.length)}
    {base : Fin faceCount} (value : Contraction surface word base) :
    WordVertexPath.Path surface.incidence.dualEdge word base base := by
  cases value with
  | empty base => exact .nil _
  | cell vertex closed reversed rotation => exact rotatedStar_path surface vertex closed reversed rotation
  | cancel before route after enter path leave remaining =>
      exact PathEndpoints.append enter
        (PathEndpoints.append path (PathEndpoints.append (WordVertexPath.reverse path) leave))
  | peel vertex closed reversed old new old_nonempty new_nonempty rotation before after enter leave remaining =>
      exact PathEndpoints.append enter
        (PathEndpoints.append (arc_paths surface vertex closed reversed old new rotation).1 leave)

end Contraction

end Purelib.Topology.Surface.Triangulation
