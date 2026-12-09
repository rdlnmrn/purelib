module

public import Purelib.Topology.Surface.Triangulation.Contraction.Adjacent
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Boundary
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Map
import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Vector.Dependent
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Realizing original finite cellular contractions

The metric-free contraction retains its actual original incidence boundary
and crossed closed vertex cells. Its realization uses those same ordered
cells in the original seam bank and retains the original star and route
transport caches in the resulting filling.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Topology.Surface.Triangulation renaming Contraction → CellularContraction
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.SignedWord (SignedGenerator)
open Purelib.Topology.Surface.Word.Vertices
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

namespace Word

/-- Read the same original seam crossing occurrences in the existing bounded signed-word owner. -/
@[expose] def signedWord {first last : Fin faceCount} (word : Word common first last) :
    List (SignedGenerator owner.internalEdges.length) :=
  word.crossings.map (fun occurrence => ⟨occurrence.1, occurrence.2⟩)

/-- Equal original signed occurrence readings retain the same actual endpoint-indexed seam word. -/
theorem eq_of_signedWord {first last : Fin faceCount} (left right : Word common first last)
    (same : left.signedWord = right.signedWord) : left = right := by
  apply ext_crossings
  exact (Map.map_inj_right (fun first last retained =>
    Prod.ext (congrArg SignedGenerator.index retained) (congrArg SignedGenerator.reversed retained))).mp same

/-- The original seam word follows its unchanged original cached dual-cell endpoints. -/
theorem signedWord_path {first last : Fin faceCount} (word : Word common first last) :
    WordVertexPath.Path surface.incidence.dualEdge word.signedWord first last := by
  induction word with
  | nil face => exact .nil _
  | cons cell reversed tail retained =>
      exact PathEndpoints.castStart (surface.incidence.dualEdge_start cell reversed)
        (.cons (retained.castStart (surface.incidence.dualEdge_finish cell reversed).symm))

/-- Adopt an original signed endpoint path as the same original seam word without searching endpoints. -/
@[expose] def ofSignedPath : (word : List (SignedGenerator owner.internalEdges.length)) →
    {first last : Fin faceCount} → WordVertexPath.Path surface.incidence.dualEdge word first last →
      Word common first last
  | [], first, _, path => (Word.nil first).cast rfl (WordVertexPath.endpoint_eq path)
  | letter :: tail, _, _, path =>
      let remaining := ofSignedPath tail
        ((WordVertexPath.tail path).castStart
          (surface.incidence.dualEdge_finish letter.index letter.reversed))
      (Word.cons letter.index letter.reversed remaining).cast
        ((surface.incidence.dualEdge_start letter.index letter.reversed).symm.trans
          (WordVertexPath.head_start path).symm) rfl

/-- Adopting an original signed endpoint path preserves its exact ordered original signed word. -/
theorem ofSignedPath_signedWord (word : List (SignedGenerator owner.internalEdges.length))
    {first last : Fin faceCount} (path : WordVertexPath.Path surface.incidence.dualEdge word first last) :
    (ofSignedPath (common := common) word path).signedWord = word := by
  induction word generalizing first last with
  | nil =>
      dsimp only [ofSignedPath, signedWord]
      rewrite (config := {transparency := .default}) [cast_crossings]
      rfl
  | cons letter tail retained =>
      dsimp only [ofSignedPath, signedWord]
      rewrite (config := {transparency := .default}) [cast_crossings]
      exact congrArg (List.cons letter) (retained _)

/-- Joining original seam words joins their same signed occurrence words. -/
theorem signedWord_append {first middle last : Fin faceCount} (left : Word common first middle)
    (right : Word common middle last) : (left.append right).signedWord = left.signedWord ++ right.signedWord :=
  (congrArg (List.map (fun occurrence : Fin owner.internalEdges.length × Bool =>
    (⟨occurrence.1, occurrence.2⟩ : SignedGenerator owner.internalEdges.length)))
      (crossings_append left right)).trans (Map.map_append _ _ _)

/-- Reversing an actual seam word reverses its original signed occurrence word. -/
theorem signedWord_reverse {first last : Fin faceCount} (word : Word common first last) :
    word.reverse.signedWord = SignedWord.reverse word.signedWord := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
      cases reversed with
      | false =>
          change (tail.reverse.append (.cons cell true (.nil _))).signedWord = _
          rewrite (config := {transparency := .default}) [signedWord_append, retained]
          exact (SignedWord.reverse_cons (⟨cell, false⟩ : SignedGenerator _) tail.signedWord).symm
      | true =>
          change (tail.reverse.append (.cons cell false (.nil _))).signedWord = _
          rewrite (config := {transparency := .default}) [signedWord_append, retained]
          exact (SignedWord.reverse_cons (⟨cell, true⟩ : SignedGenerator _) tail.signedWord).symm

/-- Original corner paths keep their same ordered original bounded signed cells on adoption as seam words. -/
theorem signedWord_ofPath {first last : Corner owner} (path : Incidence.Path surface.incidence first last) :
    (ofPath (common := common) path).signedWord = path.word :=
  congrArg (List.map (fun occurrence : Fin owner.internalEdges.length × Bool =>
    (⟨occurrence.1, occurrence.2⟩ : SignedGenerator owner.internalEdges.length))) (ofPath_crossings path)

/-- Endpoint-display transport preserves the same actual original signed occurrence word. -/
theorem signedWord_cast {first last otherFirst otherLast : Fin faceCount}
    (first_eq : first = otherFirst) (last_eq : last = otherLast) (word : Word common first last) :
    (word.cast first_eq last_eq).signedWord = word.signedWord :=
  congrArg (List.map (fun occurrence : Fin owner.internalEdges.length × Bool =>
    (⟨occurrence.1, occurrence.2⟩ : SignedGenerator owner.internalEdges.length)))
      (cast_crossings first_eq last_eq word)

end Word

namespace Filling

set_option genInjectivity false in
/-- The original star payload can be indexed by its supplied actual closed corner path. -/
structure StarCache.At (bank : Bank common) (vertex : Fin vertexCount)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first) where
  /-- The retained original seam transport along the supplied closed corner path. -/
  transport : Transport bank (Word.ofPath path)
  /-- The independently scanned corner cache along the same closed corner path. -/
  corners : CornerCache (common := common) path
  /-- The genuine reversal cache belonging to the same corner scan. -/
  backward : ReverseCache corners
  /-- The reversal cache adopts the same original corner chain. -/
  original_eq : backward.original = corners.chain
  /-- The independently scanned positive face-period cache at the corner scan terminal. -/
  period : PeriodCache corners

/-- Original transport, corner, reversal and period caches for the same actual closed vertex star. -/
abbrev StarCache (bank : Bank common) (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) :=
  StarCache.At bank vertex ((surface.links vertex).closedPath closed)

namespace StarCache

/-- Prepare the original star payload from one supplied actual path without constructing that path again. -/
@[expose] def prepareAt (bank : Bank common) (vertex : Fin vertexCount)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first) :
    At bank vertex path :=
  let retained := Transport.ofPath bank path
  let corners := common.cornerPath path
  let backward := corners.chain.reverse
  ⟨retained, corners, backward, rfl, common.facePeriod (surface.links vertex).first.face corners.terminal⟩

/-- Prepare each original star cache once from the unchanged original corner path and retained seam bank. -/
@[expose] def prepare (bank : Bank common) (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) :
    StarCache bank vertex closed :=
  let path := (surface.links vertex).closedPath closed
  prepareAt bank vertex path

variable {bank : Bank common}

/-- Adopt the same supplied original path and payload in the genuine star filling constructor.

The actual path is retained by the filling and its later coordinate builder.
Its construction equation identifies the original checked link without
replaying that link's path factory.
-/
@[expose] def fillingAt {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (pathOriginal : path = (surface.links vertex).closedPath closed)
    (cached : At bank vertex path) : Filling bank (Word.ofPath path).reverse :=
  .star vertex closed path pathOriginal cached.transport cached.corners cached.backward
    cached.original_eq cached.period

/-- Adopt the supplied original star caches directly in the original positive star filling constructor. -/
@[expose] def filling {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (cached : StarCache bank vertex closed) :
    Filling bank (Word.ofPath ((surface.links vertex).closedPath closed)).reverse :=
  fillingAt ((surface.links vertex).closedPath closed) rfl cached

/-- Adopting supplied original star caches retains their same original positive vertex occurrence. -/
theorem filling_occurrences {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (cached : StarCache bank vertex closed) : cached.filling.occurrences = [(vertex, false)] := rfl

/-- The original adopted positive star transport executes the inverse of its same supplied original cache. -/
theorem filling_transport {vertex : Fin vertexCount} {closed : (orders vertex).closed = true}
    (cached : StarCache bank vertex closed) : cached.filling.transport = cached.transport.reverse bank := rfl

end StarCache

end Filling

namespace Contraction

open Purelib.Topology.Surface.Triangulation.Contraction

/-- The actual entering piece of an original star rotation uses its same original face endpoints. -/
@[expose] def rotationFirst (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) (reversed : Bool)
    {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word) :
    Word common (surface.links vertex).first.face (rotatedStar surface vertex closed reversed rotation).anchor :=
  Word.ofSignedPath rotation.first (rotation_paths surface vertex closed reversed rotation).1

/-- The actual remaining piece of an original star rotation returns to its same original first corner face. -/
@[expose] def rotationLast (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) (reversed : Bool)
    {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word) :
    Word common (rotatedStar surface vertex closed reversed rotation).anchor (surface.links vertex).first.face :=
  Word.ofSignedPath rotation.last (rotation_paths surface vertex closed reversed rotation).2

/-- The actual rotated star boundary retains the exact scheduled original word and its original anchor. -/
@[expose] def cellWord (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) (reversed : Bool)
    {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word) :
    Word common (rotatedStar surface vertex closed reversed rotation).anchor
      (rotatedStar surface vertex closed reversed rotation).anchor :=
  Word.ofSignedPath word (rotatedStar_path surface vertex closed reversed rotation)

/-- Prepare an oriented original whole star from its supplied original positive-star caches. -/
@[expose] def originalCell (bank : Bank common) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool)
    (cached : Filling.StarCache bank vertex closed) :
    Filling bank (if reversed then Word.ofPath ((surface.links vertex).closedPath closed)
      else (Word.ofPath ((surface.links vertex).closedPath closed)).reverse) := by
  cases reversed
  · exact cached.filling
  · exact .boundary cached.filling.reverse (.of_eq (Word.reverse_reverse _))

/-- The original oriented star caches have exactly the scheduled signed original vertex. -/
theorem originalCell_occurrences (bank : Bank common) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool)
    (cached : Filling.StarCache bank vertex closed) :
    (originalCell bank vertex closed reversed cached).occurrences = [(vertex, reversed)] := by
  cases reversed <;> rfl

/-- The adopted oriented original star has the same metric-free signed original boundary. -/
theorem originalCell_signedWord (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (reversed : Bool) :
    (if reversed then Word.ofPath (common := common) ((surface.links vertex).closedPath closed)
      else (Word.ofPath (common := common) ((surface.links vertex).closedPath closed)).reverse).signedWord =
        starWord surface vertex closed reversed := by
  cases reversed
  · exact (Word.signedWord_reverse _).trans (congrArg SignedWord.reverse (Word.signedWord_ofPath _))
  · exact Word.signedWord_ofPath _

/-- The actual rotation pieces join to the same original oriented whole-star boundary. -/
theorem rotation_join (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (reversed : Bool) {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word) :
    (rotationFirst (common := common) vertex closed reversed rotation).append
        (rotationLast vertex closed reversed rotation) =
      (if reversed then Word.ofPath ((surface.links vertex).closedPath closed)
        else (Word.ofPath ((surface.links vertex).closedPath closed)).reverse) := by
  apply Word.eq_of_signedWord
  exact ((Word.signedWord_append _ _).trans
    (congrArg₂ List.append (Word.ofSignedPath_signedWord _ _) (Word.ofSignedPath_signedWord _ _))).trans
      (rotation.source_eq.symm.trans (originalCell_signedWord vertex closed reversed).symm)

/-- Rotating the retained original pieces gives exactly the scheduled actual cell word. -/
theorem rotation_join_rotated (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (reversed : Bool) {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word) :
    (rotationLast (common := common) vertex closed reversed rotation).append
        (rotationFirst vertex closed reversed rotation) = cellWord vertex closed reversed rotation := by
  apply Word.eq_of_signedWord
  exact ((Word.signedWord_append _ _).trans
    (congrArg₂ List.append (Word.ofSignedPath_signedWord _ _) (Word.ofSignedPath_signedWord _ _))).trans
      (rotation.target_eq.symm.trans (Word.ofSignedPath_signedWord _ _).symm)

/-- Build the actual rotated cell filling by adopting supplied original star and suffix transport caches. -/
@[expose] def cell (bank : Bank common) (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (reversed : Bool) {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word)
    (cached : Filling.StarCache bank vertex closed)
    (retained : Transport bank (rotationLast vertex closed reversed rotation)) :
    Filling bank (cellWord vertex closed reversed rotation) :=
  .boundary (Filling.rotate (rotationFirst vertex closed reversed rotation) retained
    (.boundary (originalCell bank vertex closed reversed cached) (.of_eq (rotation_join _ _ _ _).symm)))
      (.of_eq (rotation_join_rotated vertex closed reversed rotation))

/-- Actual original cell rotation preserves its exact original signed enclosed vertex occurrence. -/
theorem cell_occurrences (bank : Bank common) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) (reversed : Bool)
    {word : List (SignedGenerator owner.internalEdges.length)}
    (rotation : Selection.WordRotation (starWord surface vertex closed reversed) word)
    (cached : Filling.StarCache bank vertex closed)
    (retained : Transport bank (rotationLast vertex closed reversed rotation)) :
    (cell bank vertex closed reversed rotation cached retained).occurrences = [(vertex, reversed)] :=
  originalCell_occurrences bank vertex closed reversed cached

/-- Adopt the contraction's derived exact original boundary path as the same original seam word. -/
@[expose] def boundaryWord {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) : Word common base base :=
  Word.ofSignedPath word value.path

/-- The actual contracted seam boundary retains its exact scheduled ordered original cell occurrences. -/
theorem boundaryWord_signedWord {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) :
    (boundaryWord (common := common) value).signedWord = word := Word.ofSignedPath_signedWord _ _

/-- Retain only the original caches needed at each actual contraction stage.

Each crossed star retains its original transport, corner, reversal and period
records, and each rotation/attachment retains its actual original route
transport. The recursive tail is indexed by the same original next stage.
-/
@[expose] def Caches.Data (bank : Bank common) :
    {word : List (SignedGenerator owner.internalEdges.length)} → {base : Fin faceCount} →
      CellularContraction surface word base → Type
  | _, _, .empty _ => Unit
  | _, _, .cell vertex closed reversed rotation =>
      Filling.StarCache bank vertex closed × Transport bank (rotationLast vertex closed reversed rotation)
  | _, _, .cancel _ _ _ _ _ _ remaining => Caches.Data bank remaining
  | _, _, .peel vertex closed reversed _ _ _ _ rotation before _ enter _ remaining =>
      (Filling.StarCache bank vertex closed × Transport bank (rotationLast vertex closed reversed rotation)) ×
        (Transport bank (Word.ofSignedPath before enter) × Caches.Data bank remaining)

set_option genInjectivity false in
/-- Materialized original caches indexed by the same unchanged finite contraction stage and seam bank.

The payload retains each original star and route cache exactly. This owner
has a fixed runtime layout, so clients need not execute incidence cuts while
classifying a recursive Type-valued cache description. It precedes the
completed-boundary coordinate builder owned by `Filling.Realizer`.
-/
structure Caches (bank : Bank common)
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) where
  /-- The same stage-indexed original cache payload, materialized once. -/
  data : Caches.Data bank value

constructive_injectivity Caches

/-- Materialize each original star and route transport cache once before replaying the finite contraction. -/
private def prepareData (bank : Bank common) :
    {word : List (SignedGenerator owner.internalEdges.length)} → {base : Fin faceCount} →
      (value : CellularContraction surface word base) → Caches.Data bank value
  | _, _, .empty _ => ()
  | _, _, .cell vertex closed reversed rotation =>
      ⟨Filling.StarCache.prepare bank vertex closed,
        Transport.ofWord bank (rotationLast vertex closed reversed rotation)⟩
  | _, _, .cancel _ _ _ _ _ _ remaining => prepareData bank remaining
  | _, _, .peel vertex closed reversed _ _ _ _ rotation before _ enter _ remaining =>
      ⟨⟨Filling.StarCache.prepare bank vertex closed,
        Transport.ofWord bank (rotationLast vertex closed reversed rotation)⟩,
        Transport.ofWord bank (Word.ofSignedPath before enter), prepareData bank remaining⟩

/-- Replay a metric-free finite cellular contraction as an actual original seam filling.

Each crossed original star is attached along its retained proper arc. Exact
route/reverse cancellation is replayed through the original word homotopy.
The construction consumes supplied original caches; no desired filling,
scanner equality or matrix equality is an admission premise.
-/
private def fillingData (bank : Bank common) :
    {word : List (SignedGenerator owner.internalEdges.length)} → {base : Fin faceCount} →
      (value : CellularContraction surface word base) →
        Caches.Data bank value → Filling bank (boundaryWord value)
  | _, _, .empty base, _ =>
      .boundary (.empty base) (.of_eq (Word.eq_of_signedWord _ _ (boundaryWord_signedWord _).symm))
  | _, _, .cell vertex closed reversed rotation, cached =>
      cell bank vertex closed reversed rotation cached.1 cached.2
  | _, _, .cancel before route after enter path leave remaining, cached => by
      let value := CellularContraction.cancel before route after enter path leave remaining
      let initial := Word.ofSignedPath (common := common) before enter
      let retraced := Word.ofSignedPath (common := common) route path
      let final := Word.ofSignedPath (common := common) after leave
      have smaller : boundaryWord (common := common) remaining = initial.append final := by
        apply Word.eq_of_signedWord
        exact (boundaryWord_signedWord remaining).trans
          ((Word.signedWord_append initial final).trans
            (congrArg₂ List.append (Word.ofSignedPath_signedWord _ _) (Word.ofSignedPath_signedWord _ _))).symm
      let source := Filling.boundary (fillingData bank remaining cached) (.of_eq smaller)
      let grown := Filling.boundary source (Word.Homotopy.cancel_between initial retraced final).symm
      exact .boundary grown (.of_eq (by
        apply Word.eq_of_signedWord
        rewrite [Word.signedWord_append, Word.signedWord_append, Word.signedWord_append,
          Word.signedWord_reverse, Word.ofSignedPath_signedWord, Word.ofSignedPath_signedWord,
          Word.ofSignedPath_signedWord]
        exact (boundaryWord_signedWord value).symm))
  | _, _, .peel vertex closed reversed old new old_nonempty new_nonempty rotation before after enter leave remaining,
      cached => by
      let value := CellularContraction.peel vertex closed reversed old new old_nonempty new_nonempty
        rotation before after enter leave remaining
      let initial := Word.ofSignedPath (common := common) before enter
      let first := Word.ofSignedPath (common := common) old
        (arc_paths surface vertex closed reversed old new rotation).1
      let second := Word.ofSignedPath (common := common) new
        (arc_paths surface vertex closed reversed old new rotation).2
      let final := Word.ofSignedPath (common := common) after leave
      let actualCell := cell bank vertex closed reversed rotation cached.1.1 cached.1.2
      have cell_eq : cellWord (common := common) vertex closed reversed rotation =
          (second.append first.reverse).reverse := by
        apply Word.eq_of_signedWord
        rewrite [Word.signedWord_reverse, Word.signedWord_append, Word.signedWord_reverse,
          Word.ofSignedPath_signedWord, Word.ofSignedPath_signedWord, SignedWord.reverse_append,
          SignedWord.reverse_reverse]
        exact Word.ofSignedPath_signedWord _ _
      have smaller : boundaryWord (common := common) remaining = initial.append (second.append final) := by
        apply Word.eq_of_signedWord
        rewrite [Word.signedWord_append, Word.signedWord_append, Word.ofSignedPath_signedWord,
          Word.ofSignedPath_signedWord, Word.ofSignedPath_signedWord]
        exact boundaryWord_signedWord remaining
      let child := Filling.boundary (fillingData bank remaining cached.2.2) (.of_eq smaller)
      let attached := (Filling.whisker cached.2.1 (Filling.boundary actualCell (.of_eq cell_eq))).append child
      let outer := Filling.boundary attached (Word.Homotopy.exchange initial second first final)
      exact .boundary outer (.of_eq (by
        apply Word.eq_of_signedWord
        rewrite [Word.signedWord_append, Word.signedWord_append, Word.ofSignedPath_signedWord,
          Word.ofSignedPath_signedWord, Word.ofSignedPath_signedWord]
        exact (boundaryWord_signedWord value).symm))

/-- Replaying a contraction preserves exactly its derived ordered signed original vertex schedule. -/
private theorem fillingData_occurrences (bank : Bank common)
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) (cached : Caches.Data bank value) :
    (fillingData bank value cached).occurrences = value.occurrences := by
  induction value with
  | empty base => rfl
  | cell vertex closed reversed rotation => exact cell_occurrences bank vertex closed reversed rotation _ _
  | cancel before route after enter path leave remaining retained => exact retained cached
  | peel vertex closed reversed old new old_nonempty new_nonempty rotation before after enter leave remaining
      retained =>
      change (cell bank vertex closed reversed rotation cached.1.1 cached.1.2).occurrences ++
        (fillingData bank remaining cached.2.2).occurrences = _
      rewrite [cell_occurrences, retained]
      rfl

/-- Materialize all original contraction caches once without exposing a recursive runtime return layout. -/
def prepare (bank : Bank common)
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) : Caches bank value := ⟨prepareData bank value⟩

/-- Replay the actual contraction using its same supplied original materialized cache owner. -/
def filling (bank : Bank common)
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) (cached : Caches bank value) :
    Filling bank (boundaryWord value) := fillingData bank value cached.data

/-- Replaying a contraction preserves exactly its derived ordered signed original vertex schedule. -/
theorem filling_occurrences (bank : Bank common)
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) (cached : Caches bank value) :
    (filling bank value cached).occurrences = value.occurrences := fillingData_occurrences bank value cached.data

/-- Adopt a contraction filling at the supplied original seam word through its derived exact occurrence equality. -/
def fillingFor (bank : Bank common) {base : Fin faceCount} (original : Word common base base)
    (value : CellularContraction surface original.signedWord base) (cached : Caches bank value) :
    Filling bank original :=
  .boundary (filling bank value cached) (.of_eq
    (Word.eq_of_signedWord _ original (boundaryWord_signedWord value)))

/-- Adopting the supplied original boundary word retains the same derived signed original vertex occurrences. -/
theorem fillingFor_occurrences (bank : Bank common) {base : Fin faceCount} (original : Word common base base)
    (value : CellularContraction surface original.signedWord base) (cached : Caches bank value) :
    (fillingFor bank original value cached).occurrences = value.occurrences := filling_occurrences bank value cached

/-- The actual replayed filling totals precisely its metric-free schedule's signed original vertex defects. -/
theorem filling_turn (bank : Bank common)
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) (cached : Caches bank value) :
    (filling bank value cached).turn = Lifted.sum common.positive
      (Filling.vertexTurn (common := common)) value.occurrences :=
  (filling bank value cached).turn_eq.trans
    (congrArg (Lifted.sum common.positive (Filling.vertexTurn (common := common)))
      (filling_occurrences bank value cached))

/-- Independently scan the replayed actual boundary using the same retained original seam angular bank. -/
@[expose] def realize (bank : Bank common) (arcs : bank.Arcs)
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) (cached : Caches bank value) :
    Filling.Realizer (filling bank value cached) := Filling.realize arcs (filling bank value cached)

/-- The independently realized actual boundary scanner totals its same original contraction's signed defects. -/
theorem scanner_turn (bank : Bank common)
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) (cached : Caches bank value)
    (actual : Filling.Realizer (filling bank value cached))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (actual.build vector nonzero).2.turn = Lifted.sum common.positive
      (Filling.vertexTurn (common := common)) value.occurrences :=
  (actual.build_turn vector nonzero).trans (filling_turn bank value cached)

/-- Every original cell coefficient in the realized actual boundary is its derived enclosed star-chain coefficient. -/
theorem boundary_coefficient (bank : Bank common)
    {word : List (SignedGenerator owner.internalEdges.length)} {base : Fin faceCount}
    (value : CellularContraction surface word base) (cached : Caches bank value)
    (index : Fin owner.internalEdges.length) :
    (boundaryWord (common := common) value).coefficient index =
      (filling bank value cached).enclosedCoefficient index :=
  (filling bank value cached).boundary_coefficient index

end Contraction

namespace Filling

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Data.Fin.Bijection (Component)

variable {bank : Bank common}

/-- The original first link corner supplies its same retained nonzero outgoing face vector. -/
def linkVector (vertex : Fin vertexCount) : Point Rational :=
  (realization.face (surface.links vertex).first.face).triangle.edgeVectorAt (surface.links vertex).first.position

/-- The supplied actual first-corner tangent remains nonzero by the original positive triangle geometry. -/
theorem linkVector_nonzero (vertex : Fin vertexCount) :
    linkVector (realization := realization) vertex ≠ ⟨0, 0⟩ :=
  (realization.face (surface.links vertex).first.face).triangle.edgeVectorAt_nonzero
    (surface.links vertex).first.position

section

attribute [local irreducible] Purelib.Geometry.Plane.Metric.Gram.turn
  Purelib.Geometry.Plane.Metric.Gram.pairing Purelib.Data.Rat.Fraction.mul Purelib.Data.Rat.Fraction.add

set_option genInjectivity false in
/-- A closed-link reading retains its actual original star, completed realizer and one saved coordinate result. -/
structure ClosedLinkCache (bank : Bank common) (vertex : Fin vertexCount) where
  /-- The checked closed-link evidence for the original vertex. -/
  closed : (orders vertex).closed = true
  /-- The retained original star cache for the closed vertex link. -/
  star : StarCache bank vertex closed
  /-- The completed boundary realizer of the retained star filling. -/
  realizer : Realizer star.filling
  /-- The saved filled coordinate result at the original first link vector. -/
  actual : realizer.transport.Coordinates (linkVector (realization := realization) vertex)
    (linkVector_nonzero vertex)
  /-- The saved coordinate result equals the output of the retained realizer builder. -/
  actual_eq : actual = realizer.build (linkVector (realization := realization) vertex)
    (linkVector_nonzero vertex)
  /-- The saved full signed lifted turn of the coordinate result. -/
  liftedTurn : Lifted parameter
  /-- The saved lifted turn equals the coordinate refinement's scanned turn. -/
  liftedTurn_eq : liftedTurn = actual.2.turn
  /-- The once-materialized canonical seam word retained beside the original filled coordinate payload. -/
  canonicalWord : {word : Word common (surface.links vertex).first.face (surface.links vertex).first.face //
    word = (Word.ofPath ((surface.links vertex).closedPath closed)).reverse}

set_option genInjectivity false in
/-- An open-link reading retains its actual original corner caches and the same once-joined coordinate refinement. -/
structure OpenLinkCache (bank : Bank common) (vertex : Fin vertexCount) where
  /-- The checked open-link evidence for the original vertex. -/
  openLink : (orders vertex).closed = false
  /-- The retained original boundary cache for the open vertex link. -/
  cached : BoundaryCache bank vertex openLink
  /-- The once-joined coordinate refinement of the reversed corner scan and half-period. -/
  actual : CoordinateRealization.Refinement common.positive cached.corners.terminal cached.half.terminal
    (cached.backward.targets ++ cached.half.points)
  /-- The retained refinement equals the boundary cache's refinement construction. -/
  actual_eq : actual = cached.refinement
  /-- The saved full signed lifted turn of the joined coordinate refinement. -/
  liftedTurn : Lifted parameter
  /-- The saved lifted turn equals the coordinate refinement's scanned turn. -/
  liftedTurn_eq : liftedTurn = actual.turn

end

/-- The original checked link selects either its genuine closed-star reading or its genuine open-link reading.

The existing dependent sums retain each original cache and its constructor
provenance. They do not replace the manifold, path, frame or scanner owner,
and contain no desired winding, total-balance or Euler admission.
-/
abbrev LinkCache (bank : Bank common) (vertex : Fin vertexCount) :=
  PSum (ClosedLinkCache bank vertex) (OpenLinkCache bank vertex)

namespace LinkCache

/-- Adopt the same completed boundary cache in its original open-link branch.

Only the missing joined coordinate refinement and its full turn are computed.
The supplied path, transport, corner, reversal and half-turn caches remain
that exact complete original boundary-cache payload.
-/
def ofBoundaryCache (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false) (cached : BoundaryCache bank vertex openLink) :
    LinkCache bank vertex :=
  let actual := cached.refinement
  let reading := actual.turn
  .inr ⟨openLink, cached, actual, rfl, reading, rfl⟩

/-- The supplied-cache branch retains every field of its actual original open-link tuple. -/
private theorem ofBoundaryCache_original_proof (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false) (cached : BoundaryCache bank vertex openLink) :
    ofBoundaryCache bank vertex openLink cached =
      .inr ⟨openLink, cached, cached.refinement, rfl, cached.refinement.turn, rfl⟩ := rfl

/-- Read the complete original open-link tuple produced from the supplied boundary cache. -/
theorem ofBoundaryCache_original (bank : Bank common) (vertex : Fin vertexCount)
    (openLink : (orders vertex).closed = false) (cached : BoundaryCache bank vertex openLink) :
    ofBoundaryCache bank vertex openLink cached =
      .inr ⟨openLink, cached, cached.refinement, rfl, cached.refinement.turn, rfl⟩ :=
  ofBoundaryCache_original_proof bank vertex openLink cached

/-- Build each same original closed-star or open-link coordinate reading once from its checked link. -/
def prepare (bank : Bank common) (arcs : bank.Arcs) (vertex : Fin vertexCount) : LinkCache bank vertex :=
  match closed : (orders vertex).closed with
  | true =>
      let path := (surface.links vertex).closedPath closed
      let star : StarCache bank vertex closed := StarCache.prepareAt bank vertex path
      let original := StarCache.fillingAt path rfl star
      let realizer := realize arcs original
      let input := linkVector (realization := realization) vertex
      let actual := realizer.build input (linkVector_nonzero vertex)
      let reading := actual.2.turn
      let word := (Word.ofPath path).reverse
      .inl ⟨closed, star, realizer, actual, rfl, reading, rfl, ⟨word, rfl⟩⟩
  | false =>
      let cached := BoundaryCache.prepare bank vertex closed
      ofBoundaryCache bank vertex closed cached

/-- The delegated producer keeps its complete original closed or open constructor result. -/
private theorem prepare_original_proof (bank : Bank common) (arcs : bank.Arcs) (vertex : Fin vertexCount) :
    prepare bank arcs vertex =
    (match closed : (orders vertex).closed with
     | true =>
         let path := (surface.links vertex).closedPath closed
         let star : StarCache bank vertex closed := StarCache.prepareAt bank vertex path
         let original := StarCache.fillingAt path rfl star
         let realizer := realize arcs original
         let input := linkVector (realization := realization) vertex
         let actual := realizer.build input (linkVector_nonzero vertex)
         let reading := actual.2.turn
         let word := (Word.ofPath path).reverse
         .inl ⟨closed, star, realizer, actual, rfl, reading, rfl, ⟨word, rfl⟩⟩
     | false =>
         let cached := BoundaryCache.prepare bank vertex closed
         let actual := cached.refinement
         let reading := actual.turn
         .inr ⟨closed, cached, actual, rfl, reading, rfl⟩) := rfl

/-- Every original input retains the entire original link-cache producer tuple and branch. -/
theorem prepare_original (bank : Bank common) (arcs : bank.Arcs) (vertex : Fin vertexCount) :
    prepare bank arcs vertex =
    (match closed : (orders vertex).closed with
     | true =>
         let path := (surface.links vertex).closedPath closed
         let star : StarCache bank vertex closed := StarCache.prepareAt bank vertex path
         let original := StarCache.fillingAt path rfl star
         let realizer := realize arcs original
         let input := linkVector (realization := realization) vertex
         let actual := realizer.build input (linkVector_nonzero vertex)
         let reading := actual.2.turn
         let word := (Word.ofPath path).reverse
         .inl ⟨closed, star, realizer, actual, rfl, reading, rfl, ⟨word, rfl⟩⟩
     | false =>
         let cached := BoundaryCache.prepare bank vertex closed
         let actual := cached.refinement
         let reading := actual.turn
         .inr ⟨closed, cached, actual, rfl, reading, rfl⟩) :=
  prepare_original_proof bank arcs vertex

/-- Read the full signed displacement of the same saved original coordinate result without replaying a builder. -/
def turn {vertex : Fin vertexCount} : LinkCache bank vertex → Lifted parameter
  | .inl cached => cached.liftedTurn
  | .inr cached => cached.liftedTurn

/-- Selecting a genuine closed original link retains the same scalar interior contribution. -/
private theorem closed_contribution (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) :
    (Expression.vertexContribution (orders := orders) vertex).evaluate common =
      (Expression.interiorDefect (orders := orders) vertex).evaluate common := by
  unfold Expression.vertexContribution
  rewrite [closed]
  rfl

/-- Selecting a genuine open original link retains the same scalar boundary contribution. -/
private theorem open_contribution (vertex : Fin vertexCount) (openLink : (orders vertex).closed = false) :
    (Expression.vertexContribution (orders := orders) vertex).evaluate common =
      (Expression.boundaryTurning (orders := orders) vertex).evaluate common := by
  unfold Expression.vertexContribution
  rewrite [openLink]
  rfl

/-- Each saved full-link scanner derives the actual checked original interior or boundary contribution. -/
theorem turn_eq {vertex : Fin vertexCount} (cached : LinkCache bank vertex) :
    cached.turn = (Expression.vertexContribution (orders := orders) vertex).evaluate common := by
  cases cached with
  | inl cached =>
      rcases cached with ⟨closed, star, realizer, actual, actual_eq, reading, reading_eq, word⟩
      have scanned := (congrArg (fun result => result.2.turn) actual_eq).trans
        (realizer.build_turn (linkVector (realization := realization) vertex) (linkVector_nonzero vertex))
      have original := star_turn vertex closed _ rfl star.transport star.corners star.backward
        star.original_eq star.period
      change reading = _
      exact (reading_eq.trans (scanned.trans original)).trans (closed_contribution vertex closed).symm
  | inr cached =>
      rcases cached with ⟨openLink, original, actual, actual_eq, reading, reading_eq⟩
      have scanned := (congrArg CoordinateRealization.Refinement.turn actual_eq).trans original.refinement_turn
      change reading = _
      exact (reading_eq.trans scanned).trans (open_contribution vertex openLink).symm

end LinkCache

/-- Materialize one actual local coordinate result for every checked original vertex, including all components. -/
def prepareLinks (bank : Bank common) (arcs : bank.Arcs) :
    DependentVector (LinkCache bank) := DependentVector.ofFn (LinkCache.prepare bank arcs)

/-- Every bounded bank read retains exactly the original link result produced for that same original vertex. -/
theorem prepareLinks_get (bank : Bank common) (arcs : bank.Arcs) (vertex : Fin vertexCount) :
    (prepareLinks bank arcs).get vertex = LinkCache.prepare bank arcs vertex :=
  DependentVector.ofFn_get (LinkCache.prepare bank arcs) vertex

/-- Fold the actual saved closed-link readings and each retained boundary component's saved open-link readings.

These local coordinate paths have their own actual bases. The fold composes
their complete signed displacements and does not assert they are a single
globally developed coordinate boundary or a nullhomotopic surface.
-/
def linksTurn (cached : DependentVector (LinkCache bank))
    (boundary : Surface.Triangulation.BoundaryComponents surface) : Lifted parameter :=
  Lifted.compose
    (Lifted.sum common.positive (fun vertex => (cached.get vertex).turn) surface.interiorVertices)
    (Lifted.sum common.positive (fun component =>
      Lifted.sum common.positive (fun cell => (cached.get (surface.boundaryStart cell).val).turn)
        component.nodes) boundary.decomposition.components)

/-- Actual component cycles and complementary incidence assemble the saved readings into the original vertex sum. -/
theorem linksTurn_eq (cached : DependentVector (LinkCache bank))
    (boundary : Surface.Triangulation.BoundaryComponents surface) :
    linksTurn cached boundary =
      (Expression.totalContribution (orders := orders) (realization := realization.bank)).evaluate common := by
  let reading := fun vertex => (cached.get vertex).turn
  have boundaryFold : Lifted.sum common.positive (fun component =>
      Lifted.sum common.positive (fun cell => reading (surface.boundaryStart cell).val) component.nodes)
        boundary.decomposition.components = Lifted.sum common.positive reading boundary.vertices :=
    (Lifted.sum_flatMap common.positive (fun cell => reading (surface.boundaryStart cell).val)
      Component.nodes boundary.decomposition.components).symm.trans
        (Lifted.sum_map common.positive reading (fun cell => (surface.boundaryStart cell).val)
          (boundary.decomposition.components.flatMap Component.nodes)).symm
  have inventory := (Lifted.sum_append common.positive reading surface.interiorVertices boundary.vertices).symm.trans
    (Lifted.sum_permutation common.positive reading boundary.vertex_inventory_permutation)
  have each := Lifted.sum_congr common.positive (List.ofFn (fun vertex : Fin vertexCount => vertex)) reading
    (fun vertex => (Expression.vertexContribution (orders := orders) vertex).evaluate common)
    (fun vertex _member => (cached.get vertex).turn_eq)
  have expression := (Expression.evaluate_sum common
    ((List.ofFn (fun vertex : Fin vertexCount => vertex)).map
      (Expression.vertexContribution (orders := orders) (realization := realization.bank)))).trans
        (Lifted.sum_map common.positive (Expression.evaluate common) (Expression.vertexContribution (orders := orders))
          (List.ofFn (fun vertex : Fin vertexCount => vertex)))
  exact (congrArg (Lifted.compose (Lifted.sum common.positive reading surface.interiorVertices)) boundaryFold).trans
    (inventory.trans (each.trans expression.symm))

/-- All independently scanned original links and boundary components derive the independent original Euler reading.

The same retained corner enumeration and actual face dissections identify
the original vertex sum. Empty and disconnected surfaces, multiple boundary
components and arbitrary checked interior links require no global contraction.
-/
theorem linksTurn_euler (cached : DependentVector (LinkCache bank))
    (boundary : Surface.Triangulation.BoundaryComponents surface)
    (enumeration : Surface.Triangulation.CornerEnumeration surface) :
    linksTurn cached boundary = Lifted.multiple (Lifted.fullTurn common.positive) owner.eulerCharacteristic :=
  (linksTurn_eq cached boundary).trans (common.gaussBonnet enumeration)

end Filling

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.LinkCache

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Purelib.Topology.Surface.Triangulation.Gluing owner}
  {orders : VectorData (Purelib.Topology.Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount}
  {surface : Purelib.Topology.Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

/-- Read the same saved original open-link tuple from a genuinely boundary vertex's retained link cache.

The checked open-link evidence excludes the closed branch. The actual
open tuple, including its original path, completed transport and independent
corner and half-period scanners, is returned without rebuilding any cache.
-/
def boundary {vertex : Fin vertexCount} (cached : LinkCache bank vertex)
    (openLink : (orders vertex).closed = false) : OpenLinkCache bank vertex :=
  match cached with
  | .inl actual => False.elim (Bool.noConfusion (actual.closed.symm.trans openLink))
  | .inr actual => actual

/-- Reading a saved open branch retains that same complete original tuple. -/
theorem boundary_inr {vertex : Fin vertexCount} (actual : OpenLinkCache bank vertex)
    (openLink : (orders vertex).closed = false) : boundary (.inr actual) openLink = actual := by
  dsimp only [boundary]

/-- Read the same saved closed-star tuple from a genuinely interior vertex's retained checked-link cache.

The checked closed-link evidence excludes the open branch. The actual
closed tuple, including its original filling, realizer and already scanned
coordinate result, is returned without invoking any constructor again.
-/
def interior {vertex : Fin vertexCount} (cached : LinkCache bank vertex)
    (closed : (orders vertex).closed = true) : ClosedLinkCache bank vertex :=
  match cached with
  | .inl actual => actual
  | .inr actual => False.elim (Bool.noConfusion (actual.openLink.symm.trans closed))

/-- Reading a saved interior branch retains that same complete original closed-star tuple. -/
theorem interior_inl {vertex : Fin vertexCount} (actual : ClosedLinkCache bank vertex)
    (closed : (orders vertex).closed = true) : interior (.inl actual) closed = actual := by
  dsimp only [interior]

/-- A prepared closed branch retains the genuine realizer of its same supplied star cache.

The closed-link evidence selects the original constructor branch. Reading
this equation preserves the stored star, coordinate tuple and independent
scanner without executing their factories again.
-/
theorem prepare_interior_realizer (bank : Bank common) (arcs : bank.Arcs)
    (vertex : Fin vertexCount) (closed : (orders vertex).closed = true) :
    let actual := (prepare bank arcs vertex).interior closed
    actual.realizer = realize arcs actual.star.filling := by
  dsimp only [prepare]
  split
  · dsimp only [interior]
    rfl
  · rename_i openLink
    exact False.elim (Bool.noConfusion (openLink.symm.trans closed))

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.LinkCache

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Bijection (Component)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

/-- The true cyclic boundary-corner fold reads the same saved open-link contributions, including the closing step.

The inverse-indexed target word is permuted by its original stored orbit.
Actual successor incidence identifies finish/start vertices; genuine checked
open-link geometry then reads the same independently scanned link bank.
-/
theorem boundary_component_contribution (cached : DependentVector (LinkCache bank))
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length) :
    Lifted.sum common.positive (fun target => (Expression.boundaryTurning (orders := orders)
      (surface.boundaryFinish (boundary.traversal.backward target)).val).evaluate common)
      (component.orbit.nodesAfter cut) =
      Lifted.sum common.positive (fun cell => (cached.get (surface.boundaryStart cell).val).turn)
        component.nodes := by
  let contribution := fun cell =>
    (Expression.boundaryTurning (orders := orders) (surface.boundaryFinish cell).val).evaluate common
  let reading := fun cell => (cached.get (surface.boundaryStart cell).val).turn
  have ordered := (Lifted.sum_map common.positive contribution boundary.traversal.backward
    (component.orbit.nodesAfter cut)).symm.trans
      (Lifted.sum_permutation common.positive contribution (component.orbit.nodesAfter_inverse_permutation cut))
  have each : ∀ cell, contribution cell = reading (surface.nextBoundary cell) := by
    intro cell
    have joined : (surface.boundaryStart (surface.nextBoundary cell)).val = (surface.boundaryFinish cell).val :=
      congrArg Subtype.val (surface.boundaryStart_outgoing (surface.boundaryFinish cell))
    have scanned := (cached.get (surface.boundaryFinish cell).val).turn_eq
    have geometric := LinkCache.open_contribution (common := common) (surface.boundaryFinish cell).val
      (surface.boundaryFinish cell).property
    exact (scanned.trans geometric).symm.trans
      (congrArg (fun vertex => (cached.get vertex).turn) joined).symm
  exact ordered.trans ((Lifted.sum_congr common.positive component.nodes contribution
    (fun cell => reading (surface.nextBoundary cell)) (fun cell _member => each cell)).trans
      ((Lifted.sum_map common.positive reading surface.nextBoundary component.nodes).symm.trans
        (Lifted.sum_permutation common.positive reading (boundary.component_successor_permutation component))))

/-- A complete physical component retains its genuine seam displacement and the same saved boundary-link fold. -/
theorem boundary_component_turn (links : DependentVector (LinkCache bank))
    (cached : BoundaryCache.Caches bank) (arcs : bank.Arcs)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = BoundaryCache.boundaryRay common cell)
    (corners : BoundaryCache.BasedCaches cached)
    (seamRows : DependentVector (fun cell => Transport.BoundaryStep bank cell (surface.nextBoundary cell)))
    (seamRows_eq : ∀ cell, seamRows.get cell = Transport.boundaryLink bank cell
      (Word.ofPath (cached cell).path) (cached cell).transport)
    (boundary : BoundaryComponents surface) (component : Component boundary.traversal)
    (cut : Fin component.orbit.length) :
    (BoundaryCache.component common.positive rays boundary component cut
      (BoundaryCache.rows cached rays rays_eq corners (BoundaryCache.seamCoordinates cached arcs))).2.2.turn =
      Lifted.compose ((Transport.boundaryComponent bank boundary component cut seamRows).2.1.displacement arcs)
        (Lifted.sum common.positive (fun cell => (links.get (surface.boundaryStart cell).val).turn)
          component.nodes) :=
  (BoundaryCache.component_rows_seam cached arcs rays rays_eq corners seamRows seamRows_eq
    boundary component cut).trans
    (congrArg (Lifted.compose
      ((Transport.boundaryComponent bank boundary component cut seamRows).2.1.displacement arcs))
      (boundary_component_contribution links boundary component cut))

/-- All actual physical boundary components and saved interior links derive Euler with their full seam correction.

The same original component inventory and independently constructed corner
enumeration are retained. Actual cyclic incidence and the complementary
interior-link inventory derive the total; each seam word keeps its full
signed scanned displacement. No global contraction or proposed total is used.
-/
theorem boundary_components_euler (links : DependentVector (LinkCache bank))
    (cached : BoundaryCache.Caches bank) (arcs : bank.Arcs)
    (rays : VectorData (Direction parameter) owner.boundary.length)
    (rays_eq : ∀ cell, rays cell = BoundaryCache.boundaryRay common cell)
    (corners : BoundaryCache.BasedCaches cached)
    (seamRows : DependentVector (fun cell => Transport.BoundaryStep bank cell (surface.nextBoundary cell)))
    (seamRows_eq : ∀ cell, seamRows.get cell = Transport.boundaryLink bank cell
      (Word.ofPath (cached cell).path) (cached cell).transport)
    (boundary : BoundaryComponents surface) (enumeration : Surface.Triangulation.CornerEnumeration surface) :
    Lifted.compose
      (Lifted.sum common.positive (fun vertex => (links.get vertex).turn) surface.interiorVertices)
      (Lifted.sum common.positive (fun index : Fin boundary.decomposition.components.length =>
        ((BoundaryCache.components common.positive rays boundary
          (BoundaryCache.rows cached rays rays_eq corners
            (BoundaryCache.seamCoordinates cached arcs))).get index).2.2.turn)
        (List.ofFn (fun index : Fin boundary.decomposition.components.length => index))) =
      Lifted.compose (Lifted.multiple (Lifted.fullTurn common.positive) owner.eulerCharacteristic)
        (Lifted.sum common.positive (fun original : Component boundary.traversal =>
          (Transport.boundaryComponent bank boundary original
            ⟨0, original.orbit.positive⟩ seamRows).2.1.displacement arcs)
          boundary.decomposition.components) := by
  let physicalRows := BoundaryCache.rows cached rays rays_eq corners (BoundaryCache.seamCoordinates cached arcs)
  let physicalTurn := fun original : Component boundary.traversal =>
    (BoundaryCache.component common.positive rays boundary original ⟨0, original.orbit.positive⟩ physicalRows).2.2.turn
  let seamTurn := fun original : Component boundary.traversal =>
    (Transport.boundaryComponent bank boundary original ⟨0, original.orbit.positive⟩ seamRows).2.1.displacement arcs
  let localTurn := fun original : Component boundary.traversal =>
    Lifted.sum common.positive (fun cell => (links.get (surface.boundaryStart cell).val).turn) original.nodes
  let interior := Lifted.sum common.positive (fun vertex => (links.get vertex).turn) surface.interiorVertices
  have stored := Lifted.sum_congr common.positive
    (List.ofFn (fun index : Fin boundary.decomposition.components.length => index))
    (fun index => ((BoundaryCache.components common.positive rays boundary physicalRows).get index).2.2.turn)
    (fun index => physicalTurn (boundary.component index)) (fun index _member =>
      congrArg (fun actual => actual.2.2.turn)
        (BoundaryCache.components_get common.positive rays boundary physicalRows index))
  have ordered := stored.trans
    (Lifted.sum_getElem common.positive physicalTurn boundary.decomposition.components)
  have each := (Lifted.sum_congr common.positive boundary.decomposition.components physicalTurn
    (fun original => Lifted.compose (seamTurn original) (localTurn original))
    (fun original _member => boundary_component_turn links cached arcs rays rays_eq corners seamRows seamRows_eq
      boundary original ⟨0, original.orbit.positive⟩)).trans
        (Lifted.sum_compose common.positive seamTurn localTurn boundary.decomposition.components)
  have regroup : ∀ first second third : Lifted parameter,
      Lifted.compose first (Lifted.compose second third) = Lifted.compose (Lifted.compose first third) second := by
    intro first second third
    rewrite [Lifted.compose_comm second third, ← Lifted.compose_assoc]
    rfl
  have euler : Lifted.compose interior
      (Lifted.sum common.positive localTurn boundary.decomposition.components) =
        Lifted.multiple (Lifted.fullTurn common.positive) owner.eulerCharacteristic :=
    linksTurn_euler links boundary enumeration
  exact (congrArg (Lifted.compose interior) (ordered.trans each)).trans
    ((regroup interior (Lifted.sum common.positive seamTurn boundary.decomposition.components)
      (Lifted.sum common.positive localTurn boundary.decomposition.components)).trans
        (congrArg (fun reading => Lifted.compose reading
          (Lifted.sum common.positive seamTurn boundary.decomposition.components)) euler))

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.LinkCache

open Purelib.Topology.Polygon
open Purelib.Topology
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common} {vertex : Fin vertexCount}

/-- The closed branch preserves the same retained filled-turn field. -/
private theorem turn_inl_proof (cached : ClosedLinkCache bank vertex) :
    turn (.inl cached) = cached.liftedTurn := rfl

/-- The actual closed branch reads its same already retained complete original filled turn. -/
theorem turn_inl (cached : ClosedLinkCache bank vertex) :
    turn (.inl cached) = cached.liftedTurn := turn_inl_proof cached

/-- The open branch preserves the same retained link-turn field. -/
private theorem turn_inr_proof (cached : OpenLinkCache bank vertex) :
    turn (.inr cached) = cached.liftedTurn := rfl

/-- The actual open branch reads its same already retained complete original link turn. -/
theorem turn_inr (cached : OpenLinkCache bank vertex) :
    turn (.inr cached) = cached.liftedTurn := turn_inr_proof cached

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.LinkCache

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology.Polygon
open Purelib.Topology
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

/-- The all-link operation retains its same two original complete ordered turn folds. -/
private theorem linksTurn_folds_proof (cached : Purelib.Data.Vector.DependentVector (LinkCache bank))
    (boundary : Surface.Triangulation.BoundaryComponents surface) :
    linksTurn cached boundary = Lifted.compose
      (Lifted.sum common.positive (fun vertex => (cached.get vertex).turn) surface.interiorVertices)
      (Lifted.sum common.positive (fun component => Lifted.sum common.positive
        (fun cell => (cached.get (surface.boundaryStart cell).val).turn) component.nodes)
        boundary.decomposition.components) := rfl

/-- Read the whole original all-link fold without exposing its construction body. -/
theorem linksTurn_folds (cached : Purelib.Data.Vector.DependentVector (LinkCache bank))
    (boundary : Surface.Triangulation.BoundaryComponents surface) :
    linksTurn cached boundary = Lifted.compose
      (Lifted.sum common.positive (fun vertex => (cached.get vertex).turn) surface.interiorVertices)
      (Lifted.sum common.positive (fun component => Lifted.sum common.positive
        (fun cell => (cached.get (surface.boundaryStart cell).val).turn) component.nodes)
        boundary.decomposition.components) := linksTurn_folds_proof cached boundary

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling
