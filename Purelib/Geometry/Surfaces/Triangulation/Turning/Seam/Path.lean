module

public import Purelib.Geometry.Plane.Metric.Isometry
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
public import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Cached transport along original paired cells

The bank retains each original seam and computes its inverse once. An ordered
word keeps its actual cells, orientations and original face endpoints. Its
transport constructs one matrix product from the retained crossing maps and
proves isometry and parameter agreement on those same original charts.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

/-- The actual source corner of one original cell in its retained orientation. -/
@[expose] def sourceCorner (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    Surface.Triangulation.Corner owner := surface.incidence.corner (.interior cell reversed)

/-- The actual target corner of the same original cell in its opposite orientation. -/
@[expose] def targetCorner (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    Surface.Triangulation.Corner owner := sourceCorner (surface := surface) cell (!reversed)

/-- The computed inverse of an original retained seam, indexed by that exact seam.

The original forward map remains the inverse's owner. Its isometry reverses
the original charts without preparing either face again. -/
abbrev Reverse {cell : Fin owner.internalEdges.length} (seam : Seam common cell) :=
  Gram.Isometry.Cached (inputs (targetCorner (surface := surface) cell false).face).form
    (inputs (sourceCorner (surface := surface) cell false).face).form seam.transition.map.inverse
    seam.transition.isometry.parameterMap.inverse

namespace Reverse

/-- Compute the original seam's inverse once and adopt it in the reverse isometry certificate. -/
@[expose] def ofSeam {cell : Fin owner.internalEdges.length} (seam : Seam common cell) : Reverse seam :=
  let map := seam.transition.map.inverse
  let isometry := seam.transition.isometry.inverse map rfl
  ⟨map, rfl, isometry, seam.transition.isometry.parameterMap_inverse map rfl⟩

/-- The reverse map transports parameters between the same original faces in reverse order. -/
theorem between_eq {cell : Fin owner.internalEdges.length} {seam : Seam common cell} (reverse : Reverse seam) :
    reverse.isometry.parameterMap = common.between
      (targetCorner (surface := surface) cell false).face (sourceCorner (surface := surface) cell false).face := by
  rewrite [reverse.parameterMap_eq, seam.parameterMap_eq]
  exact common.between_inverse _ _

/-- The retained inverse sends the original target edge to the opposite original source edge. -/
theorem edge_readback {cell : Fin owner.internalEdges.length} {seam : Seam common cell} (reverse : Reverse seam) :
    transform reverse.map.matrix
      ((realization.face (targetCorner (surface := surface) cell false).face).triangle.edgeVectorAt
        (targetCorner (surface := surface) cell false).position) =
      opposite ((realization.face (sourceCorner (surface := surface) cell false).face).triangle.edgeVectorAt
        (sourceCorner (surface := surface) cell false).position) := by
  have recovered := congrArg (transform reverse.map.matrix) seam.edge_readback
  rewrite [reverse.map_eq, Point.Vector.transform_inverse_after, Point.Vector.transform_opposite] at recovered
  have reversed := congrArg opposite recovered
  rewrite [Point.Vector.opposite_opposite] at reversed
  rewrite [reverse.map_eq]
  exact reversed.symm

end Reverse

set_option genInjectivity false in
/-- A materialized bank of original seams and their retained inverse caches.

Every inverse is indexed by the exact stored original seam at the same cell.
Crossing lookup returns these caches and never constructs another frame. -/
structure Bank (common : CommonParameter realization.bank parameter) where
  /-- The materialized original seam bank. -/
  seams : DependentVector (fun cell : Fin owner.internalEdges.length => Seam common cell)
  /-- The inverse bank keeps each same original seam as its nominal parent. -/
  reverses : DependentVector (fun cell => Reverse (seams.get cell))

constructive_injectivity Bank

namespace Bank

/-- Adopt supplied original seams and materialize each original seam's inverse once. -/
@[expose] def ofSeams (seams : DependentVector (fun cell : Fin owner.internalEdges.length => Seam common cell)) :
    Bank common :=
  let reverses := DependentVector.ofFn (fun cell => Reverse.ofSeam (seams.get cell))
  ⟨seams, reverses⟩

/-- Construct all original cell seams once before constructing the same cells' inverse caches. -/
@[expose] def ofCommon (common : CommonParameter realization.bank parameter) : Bank common :=
  let seams := DependentVector.ofFn (Seam.ofCell common)
  ofSeams seams

/-- Adopting a seam bank keeps that same stored original bank literally. -/
theorem ofSeams_seams (seams : DependentVector (fun cell : Fin owner.internalEdges.length => Seam common cell)) :
    (ofSeams seams).seams = seams := rfl

/-- Each materialized original cell reads the seam constructed for that same original common bank and cell. -/
theorem ofCommon_seam (common : CommonParameter realization.bank parameter) (cell : Fin owner.internalEdges.length) :
    (ofCommon common).seams.get cell = Seam.ofCell common cell :=
  DependentVector.ofFn_get (Seam.ofCell common) cell

/-- Read the same cached forward or inverse matrix at the actual original cell and orientation. -/
@[expose] def map (bank : Bank common) (cell : Fin owner.internalEdges.length) : Bool → Matrix2.Invertible Rational
  | false => (bank.seams.get cell).transition.map
  | true => (bank.reverses.get cell).map

/-- The selected crossing cache preserves the actual original source and target metrics. -/
@[expose] def isometry (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    Gram.Isometry (inputs (sourceCorner (surface := surface) cell reversed).face).form
      (inputs (targetCorner (surface := surface) cell reversed).face).form (bank.map cell reversed) :=
  match reversed with
  | false => (bank.seams.get cell).transition.isometry
  | true => (bank.reverses.get cell).isometry

/-- Every actual selected crossing uses the same retained original face-to-face parameter map. -/
theorem parameterMap_eq (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    (bank.isometry cell reversed).parameterMap = common.between
      (sourceCorner (surface := surface) cell reversed).face
      (targetCorner (surface := surface) cell reversed).face := by
  cases reversed with
  | false => exact (bank.seams.get cell).parameterMap_eq
  | true => exact (bank.reverses.get cell).between_eq

/-- Reversing an original cell reads the inverse of its same cached oriented crossing map. -/
theorem map_reverse (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    bank.map cell (!reversed) = (bank.map cell reversed).inverse := by
  cases reversed with
  | false => exact (bank.reverses.get cell).map_eq
  | true =>
      change (bank.seams.get cell).transition.map = (bank.reverses.get cell).map.inverse
      rewrite [(bank.reverses.get cell).map_eq]
      exact (Matrix2.Invertible.inverse_inverse _).symm

/-- Every original selected crossing maps its actual outgoing edge to the opposite actual target edge. -/
theorem edge_readback (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    transform (bank.map cell reversed).matrix
      ((realization.face (sourceCorner (surface := surface) cell reversed).face).triangle.edgeVectorAt
        (sourceCorner (surface := surface) cell reversed).position) =
      opposite ((realization.face (targetCorner (surface := surface) cell reversed).face).triangle.edgeVectorAt
        (targetCorner (surface := surface) cell reversed).position) := by
  cases reversed with
  | false => exact (bank.seams.get cell).edge_readback
  | true => exact (bank.reverses.get cell).edge_readback

/-- The selected cached seam frame has its actual outgoing or opposite target axis. -/
abbrev frameAxis (_bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool) : Point Rational :=
  let occurrence := sourceCorner (surface := surface) cell reversed
  let axis := (realization.face occurrence.face).triangle.edgeVectorAt occurrence.position
  if reversed then opposite axis else axis

/-- Select the original retained source or opposite-target frame of an oriented seam occurrence.

The returned frame is the same cached record in the supplied bank. Its
metric, common parameter and actual signed axis remain original indices;
neither a frame nor its inverse is computed by this lookup.
-/
@[expose] def frame (bank : Bank common) (cell : Fin owner.internalEdges.length) : (reversed : Bool) →
    Gram.Frame (inputs (sourceCorner (surface := surface) cell reversed).face).form
      (common.maps.get (sourceCorner (surface := surface) cell reversed).face) (frameAxis bank cell reversed)
  | false => (bank.seams.get cell).source
  | true => (bank.seams.get cell).target

/-- Forward lookup preserves the complete supplied source frame. -/
theorem frame_source_original (bank : Bank common) (cell : Fin owner.internalEdges.length) :
    bank.frame cell false = (bank.seams.get cell).source := rfl

/-- Reverse lookup preserves the complete supplied opposite-target frame. -/
theorem frame_target_original (bank : Bank common) (cell : Fin owner.internalEdges.length) :
    bank.frame cell true = (bank.seams.get cell).target := rfl

end Bank

set_option genInjectivity false in
/-- An ordered word of oriented cells with endpoints in their original faces.

The endpoint table reads each original cell at either orientation. A word
keeps the exact bounded cell and orientation at every crossing; consecutive
crossings meet at the same original face.
-/
inductive FaceWord {α : Sort u} (tag : α) {cellCount faceCount : Nat} (face : Fin cellCount → Bool → Fin faceCount) :
    Fin faceCount → Fin faceCount → Type where
  /-- The empty word at an original face. -/
  | nil (original : Fin faceCount) : FaceWord tag face original original
  /-- Cross one original cell and continue from its opposite occurrence. -/
  | cons (cell : Fin cellCount) (reversed : Bool) {last : Fin faceCount}
      (tail : FaceWord tag face (face cell (!reversed)) last) : FaceWord tag face (face cell reversed) last

constructive_injectivity FaceWord

namespace FaceWord

variable {α : Sort u} {tag : α} {cellCount faceCount : Nat} {face : Fin cellCount → Bool → Fin faceCount}

/-- Transport only the displayed endpoint indices. -/
@[expose] def cast {first last otherFirst otherLast : Fin faceCount} (first_eq : first = otherFirst)
    (last_eq : last = otherLast) (word : FaceWord tag face first last) : FaceWord tag face otherFirst otherLast := by
  cases first_eq
  cases last_eq
  exact word

/-- Read the exact original cells and orientations in crossing order. -/
@[expose] def crossings : {first last : Fin faceCount} → FaceWord tag face first last → List (Fin cellCount × Bool)
  | _, _, .nil _ => []
  | _, _, .cons cell reversed tail => (cell, reversed) :: tail.crossings

/-- Changing endpoints retains the original crossings. -/
theorem cast_crossings {first last otherFirst otherLast : Fin faceCount}
    (first_eq : first = otherFirst) (last_eq : last = otherLast) (word : FaceWord tag face first last) :
    (word.cast first_eq last_eq).crossings = word.crossings := by
  cases first_eq
  cases last_eq
  rfl

/-- Equal crossings determine a word after transporting its endpoints. -/
private theorem cast_eq_of_crossings {first last : Fin faceCount} (left : FaceWord tag face first last) :
    ∀ {otherFirst otherLast : Fin faceCount} (right : FaceWord tag face otherFirst otherLast)
      (first_eq : first = otherFirst) (last_eq : last = otherLast),
      left.crossings = right.crossings → left.cast first_eq last_eq = right := by
  induction left with
  | nil face =>
      intro otherFirst otherLast right first_eq last_eq same
      cases right with
      | nil otherFace => cases first_eq; rfl
      | cons cell reversed tail => nomatch same
  | cons cell reversed tail retained =>
      intro otherFirst otherLast right first_eq last_eq same
      cases right with
      | nil _ => nomatch same
      | cons otherCell otherReversed otherTail =>
          have entries := List.cons.inj same
          have cell_eq := congrArg (fun entry => entry.1) entries.1
          have orientation_eq := congrArg (fun entry => entry.2) entries.1
          cases cell_eq
          cases orientation_eq
          cases last_eq
          exact congrArg (FaceWord.cons cell reversed) (retained otherTail rfl rfl entries.2)

/-- Equal actual ordered crossing occurrences determine the same endpoint-indexed original word. -/
theorem ext_crossings {first last : Fin faceCount} (left right : FaceWord tag face first last)
    (same : left.crossings = right.crossings) : left = right := cast_eq_of_crossings left right rfl rfl same

/-- Concatenate words at the same original face. -/
@[expose] def append {first middle last : Fin faceCount} (left : FaceWord tag face first middle)
    (right : FaceWord tag face middle last) : FaceWord tag face first last :=
  match left with
  | .nil _ => right
  | .cons cell reversed tail => .cons cell reversed (tail.append right)

/-- Concatenation keeps the ordered original crossings of both words. -/
theorem crossings_append {first middle last : Fin faceCount} (left : FaceWord tag face first middle)
    (right : FaceWord tag face middle last) : (left.append right).crossings = left.crossings ++ right.crossings := by
  induction left with
  | nil original => rfl
  | cons cell reversed tail retained => exact congrArg (List.cons (cell, reversed)) (retained right)

/-- Appending the actual empty target word retains the same original word. -/
theorem append_nil {first last : Fin faceCount} (word : FaceWord tag face first last) :
    word.append (.nil last) = word := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained => exact congrArg (FaceWord.cons cell reversed) retained

/-- Reassociation preserves the same actual three original words and their ordered intermediate faces. -/
theorem append_assoc {first middle next last : Fin faceCount} (left : FaceWord tag face first middle)
    (middleWord : FaceWord tag face middle next) (right : FaceWord tag face next last) :
    (left.append middleWord).append right = left.append (middleWord.append right) := by
  induction left with
  | nil face => rfl
  | cons cell reversed tail retained => exact congrArg (FaceWord.cons cell reversed) (retained middleWord)

/-- Reverse crossing order and the orientation of each original cell. -/
@[expose] def reverse : {first last : Fin faceCount} → FaceWord tag face first last → FaceWord tag face last first
  | _, _, .nil original => .nil original
  | _, _, .cons cell false tail => tail.reverse.append (.cons cell true (.nil _))
  | _, _, .cons cell true tail => tail.reverse.append (.cons cell false (.nil _))

/-- Reversal reads the same original cells in reverse order with opposite orientations. -/
theorem crossings_reverse {first last : Fin faceCount} (word : FaceWord tag face first last) :
    word.reverse.crossings = word.crossings.reverse.map (fun occurrence => (occurrence.1, !occurrence.2)) := by
  induction word with
  | nil original => rfl
  | cons cell reversed tail retained =>
    cases reversed
    · change (tail.reverse.append (.cons cell true (.nil _))).crossings = _
      rewrite [crossings_append, retained]
      change _ = ((cell, false) :: tail.crossings).reverse.map (fun occurrence => (occurrence.1, !occurrence.2))
      rewrite [Reverse.reverse_cons, Map.map_append]
      rfl
    · change (tail.reverse.append (.cons cell false (.nil _))).crossings = _
      rewrite [crossings_append, retained]
      change _ = ((cell, true) :: tail.crossings).reverse.map (fun occurrence => (occurrence.1, !occurrence.2))
      rewrite [Reverse.reverse_cons, Map.map_append]
      rfl

/-- Reversing concatenated actual original words reverses their same retained occurrence order. -/
theorem reverse_append {first middle last : Fin faceCount} (left : FaceWord tag face first middle)
    (right : FaceWord tag face middle last) : (left.append right).reverse = right.reverse.append left.reverse := by
  induction left with
  | nil face => exact (append_nil right.reverse).symm
  | cons cell reversed tail retained =>
      cases reversed with
      | false =>
          change ((tail.append right).reverse.append (.cons cell true (.nil _))) = _
          rewrite [retained]
          exact append_assoc right.reverse tail.reverse (.cons cell true (.nil _))
      | true =>
          change ((tail.append right).reverse.append (.cons cell false (.nil _))) = _
          rewrite [retained]
          exact append_assoc right.reverse tail.reverse (.cons cell false (.nil _))

/-- Reversing every actual original occurrence twice recovers the same endpoint-indexed original word. -/
theorem reverse_reverse {first last : Fin faceCount} (word : FaceWord tag face first last) :
    word.reverse.reverse = word := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
      cases reversed with
      | false =>
          change (tail.reverse.append (.cons cell true (.nil _))).reverse = _
          rewrite [reverse_append, retained]
          rfl
      | true =>
          change (tail.reverse.append (.cons cell false (.nil _))).reverse = _
          rewrite [reverse_append, retained]
          rfl

end FaceWord

set_option genInjectivity false in
/-- An ordered finite word of original paired cells with its original face endpoints.

Each successive crossing starts at the actual target face of the preceding
crossing. The word retains its cells and orientations independently of any
matrix product or projected holonomy. -/
inductive Word (common : CommonParameter realization.bank parameter) : Fin faceCount → Fin faceCount → Type where
  /-- The empty word at the same original face. -/
  | nil (face : Fin faceCount) : Word common face face
  /-- An original oriented cell followed by a word starting at that cell's actual target face. -/
  | cons (cell : Fin owner.internalEdges.length) (reversed : Bool) {last : Fin faceCount}
      (tail : Word common (targetCorner (surface := surface) cell reversed).face last) :
      Word common (sourceCorner (surface := surface) cell reversed).face last

constructive_injectivity Word

namespace Word

/-- Transport the same original ordered word across displayed equalities of its actual face endpoints. -/
@[expose] def cast {first last otherFirst otherLast : Fin faceCount} (first_eq : first = otherFirst)
    (last_eq : last = otherLast) (word : Word common first last) : Word common otherFirst otherLast := by
  cases first_eq
  cases last_eq
  exact word

/-- Read the same ordered original cells and orientations without computing any crossing matrix. -/
@[expose] def crossings : {first last : Fin faceCount} → Word common first last →
    List (Fin owner.internalEdges.length × Bool)
  | _, _, .nil _ => []
  | _, _, .cons cell reversed tail => (cell, reversed) :: tail.crossings

/-- Transporting endpoint indices retains the exact original ordered cells and orientations of the same word. -/
theorem cast_crossings {first last otherFirst otherLast : Fin faceCount}
    (first_eq : first = otherFirst) (last_eq : last = otherLast) (word : Word common first last) :
    (word.cast first_eq last_eq).crossings = word.crossings := by
  cases first_eq
  cases last_eq
  rfl

/-- Equal ordered crossings and displayed endpoints retain the same actual original word under endpoint transport. -/
private theorem cast_eq_of_crossings {first last : Fin faceCount} (left : Word common first last) :
    ∀ {otherFirst otherLast : Fin faceCount} (right : Word common otherFirst otherLast)
      (first_eq : first = otherFirst) (last_eq : last = otherLast),
      left.crossings = right.crossings → left.cast first_eq last_eq = right := by
  induction left with
  | nil face =>
      intro otherFirst otherLast right first_eq last_eq same
      cases right with
      | nil otherFace => cases first_eq; rfl
      | cons cell reversed tail => nomatch same
  | cons cell reversed tail retained =>
      intro otherFirst otherLast right first_eq last_eq same
      cases right with
      | nil _ => nomatch same
      | cons otherCell otherReversed otherTail =>
          have entries := List.cons.inj same
          have cell_eq := congrArg (fun entry => entry.1) entries.1
          have orientation_eq := congrArg (fun entry => entry.2) entries.1
          cases cell_eq
          cases orientation_eq
          cases last_eq
          exact congrArg (Word.cons cell reversed) (retained otherTail rfl rfl entries.2)

/-- Equal actual ordered crossing occurrences determine the same endpoint-indexed original word. -/
theorem ext_crossings {first last : Fin faceCount} (left right : Word common first last)
    (same : left.crossings = right.crossings) : left = right := cast_eq_of_crossings left right rfl rfl same

/-- Multiply the same retained original crossing matrices in their actual application order. -/
@[expose] def matrix (bank : Bank common) : {first last : Fin faceCount} → Word common first last →
    Matrix2.Invertible Rational
  | _, _, .nil _ => Matrix2.Invertible.identity (by decide)
  | _, _, .cons cell reversed tail => Matrix2.Invertible.mul (matrix bank tail) (bank.map cell reversed)

/-- Transporting endpoint indices reads the same original matrix product from the same retained seam bank. -/
theorem cast_matrix (bank : Bank common) {first last otherFirst otherLast : Fin faceCount}
    (first_eq : first = otherFirst) (last_eq : last = otherLast) (word : Word common first last) :
    (word.cast first_eq last_eq).matrix bank = word.matrix bank := by
  cases first_eq
  cases last_eq
  rfl

/-- Genuine chart-matrix readbacks telescope the same retained original crossing word to its endpoint chart maps.

Every input readback concerns one actual original cell and orientation.
The derived equality reads the original word product, preserving crossing
order and multiplicity; it assumes no closed-word or holonomy conclusion.
-/
theorem matrix_of_maps (bank : Bank common) (charts : VectorData (Matrix2.Invertible Rational) faceCount)
    (crossing : ∀ cell reversed, bank.map cell reversed = Matrix2.Invertible.mul
      (charts (targetCorner (surface := surface) cell reversed).face).inverse
      (charts (sourceCorner (surface := surface) cell reversed).face))
    {first last : Fin faceCount} (word : Word common first last) :
    word.matrix bank = Matrix2.Invertible.mul (charts last).inverse (charts first) := by
  induction word with
  | nil face => exact (Matrix2.Invertible.inverse_mul (by decide) (charts face)).symm
  | cons cell reversed tail retained =>
      change Matrix2.Invertible.mul (tail.matrix bank) (bank.map cell reversed) = _
      rewrite [retained, crossing, Matrix2.Invertible.mul_assoc,
        ← Matrix2.Invertible.mul_assoc
          (charts (targetCorner (surface := surface) cell reversed).face)
          (charts (targetCorner (surface := surface) cell reversed).face).inverse (charts _),
        Matrix2.Invertible.mul_inverse (by decide), Matrix2.Invertible.identity_mul]
      rfl

/-- The same original transported endpoint has the exact initial physical vector under the retained chart maps. -/
theorem physical_endpoint (bank : Bank common) (charts : VectorData (Matrix2.Invertible Rational) faceCount)
    (crossing : ∀ cell reversed, bank.map cell reversed = Matrix2.Invertible.mul
      (charts (targetCorner (surface := surface) cell reversed).face).inverse
      (charts (sourceCorner (surface := surface) cell reversed).face))
    {first last : Fin faceCount} (word : Word common first last) (vector : Point Rational) :
    transform (charts last).matrix (transform (word.matrix bank).matrix vector) =
      transform (charts first).matrix vector := by
  rewrite [word.matrix_of_maps bank charts crossing]
  change transform (charts last).matrix
    (transform (Matrix2.mul (charts last).inverse.matrix (charts first).matrix) vector) = _
  rewrite [Point.Vector.transform_mul, Point.Vector.transform_after_inverse]
  rfl

/-- Concatenate two original words sharing their actual original intermediate face. -/
@[expose] def append {first middle last : Fin faceCount} (left : Word common first middle)
    (right : Word common middle last) : Word common first last :=
  match left with
  | .nil _ => right
  | .cons cell reversed tail => .cons cell reversed (tail.append right)

/-- Concatenation retains both actual original crossing words in their original order. -/
theorem crossings_append {first middle last : Fin faceCount} (left : Word common first middle)
    (right : Word common middle last) : (left.append right).crossings = left.crossings ++ right.crossings := by
  induction left with
  | nil face => rfl
  | cons cell reversed tail retained => exact congrArg (List.cons (cell, reversed)) (retained right)

/-- Appending the actual empty target word retains the same original word. -/
theorem append_nil {first last : Fin faceCount} (word : Word common first last) :
    word.append (.nil last) = word := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained => exact congrArg (Word.cons cell reversed) retained

/-- Reassociation preserves the same actual three original words and their ordered intermediate faces. -/
theorem append_assoc {first middle next last : Fin faceCount} (left : Word common first middle)
    (middleWord : Word common middle next) (right : Word common next last) :
    (left.append middleWord).append right = left.append (middleWord.append right) := by
  induction left with
  | nil face => rfl
  | cons cell reversed tail retained => exact congrArg (Word.cons cell reversed) (retained middleWord)

/-- Concatenated original words have the product of their two actual matrix computations. -/
theorem matrix_append (bank : Bank common) {first middle last : Fin faceCount} (left : Word common first middle)
    (right : Word common middle last) :
    (left.append right).matrix bank = Matrix2.Invertible.mul (right.matrix bank) (left.matrix bank) := by
  induction left with
  | nil face => exact (Matrix2.Invertible.mul_identity (by decide) (right.matrix bank)).symm
  | cons cell reversed tail retained =>
      change Matrix2.Invertible.mul ((tail.append right).matrix bank) (bank.map cell reversed) = _
      rewrite [retained]
      exact Matrix2.Invertible.mul_assoc _ _ _

/-- Reverse the same original word, reversing each original cell orientation and the application order. -/
@[expose] def reverse : {first last : Fin faceCount} → Word common first last → Word common last first
  | _, _, .nil face => .nil face
  | _, _, .cons cell false tail => tail.reverse.append (.cons cell true (.nil _))
  | _, _, .cons cell true tail => tail.reverse.append (.cons cell false (.nil _))

/-- Reversal retains the original ordered cells in reverse order with each original orientation inverted. -/
theorem crossings_reverse {first last : Fin faceCount} (word : Word common first last) :
    word.reverse.crossings = word.crossings.reverse.map (fun occurrence => (occurrence.1, !occurrence.2)) := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
    cases reversed
    · change (tail.reverse.append (.cons cell true (.nil _))).crossings = _
      rewrite (config := {transparency := .default}) [crossings_append, retained]
      change _ = ((cell, false) :: tail.crossings).reverse.map (fun occurrence => (occurrence.1, !occurrence.2))
      rewrite [Reverse.reverse_cons, Map.map_append]
      rfl
    · change (tail.reverse.append (.cons cell false (.nil _))).crossings = _
      rewrite (config := {transparency := .default}) [crossings_append, retained]
      change _ = ((cell, true) :: tail.crossings).reverse.map (fun occurrence => (occurrence.1, !occurrence.2))
      rewrite [Reverse.reverse_cons, Map.map_append]
      rfl

/-- Reversing concatenated actual original words reverses their same retained occurrence order. -/
theorem reverse_append {first middle last : Fin faceCount} (left : Word common first middle)
    (right : Word common middle last) : (left.append right).reverse = right.reverse.append left.reverse := by
  induction left with
  | nil face => exact (append_nil right.reverse).symm
  | cons cell reversed tail retained =>
      cases reversed with
      | false =>
          change ((tail.append right).reverse.append (.cons cell true (.nil _))) = _
          rewrite [retained]
          exact append_assoc right.reverse tail.reverse (.cons cell true (.nil _))
      | true =>
          change ((tail.append right).reverse.append (.cons cell false (.nil _))) = _
          rewrite [retained]
          exact append_assoc right.reverse tail.reverse (.cons cell false (.nil _))

/-- Reversing every actual original occurrence twice recovers the same endpoint-indexed original word. -/
theorem reverse_reverse {first last : Fin faceCount} (word : Word common first last) : word.reverse.reverse = word := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
      cases reversed with
      | false =>
          change (tail.reverse.append (.cons cell true (.nil _))).reverse = _
          rewrite (config := {transparency := .default}) [reverse_append, retained]
          rfl
      | true =>
          change (tail.reverse.append (.cons cell false (.nil _))).reverse = _
          rewrite (config := {transparency := .default}) [reverse_append, retained]
          rfl

/-- Reversing the same endpoint-transported original word transports the original reversed word at swapped endpoints. -/
theorem cast_reverse {first last otherFirst otherLast : Fin faceCount}
    (first_eq : first = otherFirst) (last_eq : last = otherLast) (word : Word common first last) :
    word.reverse.cast last_eq first_eq = (word.cast first_eq last_eq).reverse := by
  cases first_eq
  cases last_eq
  rfl

/-- Transporting the same intermediate face of an actual based loop preserves its complete original conjugate word. -/
theorem cast_conjugate {first last otherLast : Fin faceCount} (last_eq : last = otherLast)
    (route : Word common first last) (loop : Word common last last) :
    (route.cast rfl last_eq).append ((loop.cast last_eq last_eq).append (route.cast rfl last_eq).reverse) =
      route.append (loop.append route.reverse) := by
  cases last_eq
  rfl

/-- Reversing an original based loop retains its same entering route and exact reversed return route. -/
theorem reverse_conjugate {first last : Fin faceCount} (route : Word common first last)
    (loop : Word common last last) :
    (route.append (loop.append route.reverse)).reverse = route.append (loop.reverse.append route.reverse) := by
  rewrite [reverse_append, reverse_append, reverse_reverse]
  exact append_assoc _ _ _

/-- The actual reversed original word computes the inverse of its original matrix product. -/
theorem matrix_reverse (bank : Bank common) {first last : Fin faceCount} (word : Word common first last) :
    word.reverse.matrix bank = (word.matrix bank).inverse := by
  induction word with
  | nil face => exact (Matrix2.Invertible.inverse_identity (by decide)).symm
  | cons cell reversed tail retained =>
      cases reversed with
      | false =>
          change (tail.reverse.append (.cons cell true (.nil _))).matrix bank = _
          rewrite (config := {transparency := .default}) [matrix_append, retained]
          change Matrix2.Invertible.mul
            (Matrix2.Invertible.mul (Matrix2.Invertible.identity (by decide)) (bank.map cell true))
            (tail.matrix bank).inverse = _
          have inverse : bank.map cell true = (bank.map cell false).inverse := bank.map_reverse cell false
          rewrite [Matrix2.Invertible.identity_mul, inverse]
          exact (Matrix2.Invertible.inverse_product (by decide) _ _).symm
      | true =>
          change (tail.reverse.append (.cons cell false (.nil _))).matrix bank = _
          rewrite (config := {transparency := .default}) [matrix_append, retained]
          change Matrix2.Invertible.mul
            (Matrix2.Invertible.mul (Matrix2.Invertible.identity (by decide)) (bank.map cell false))
            (tail.matrix bank).inverse = _
          have inverse : bank.map cell false = (bank.map cell true).inverse := bank.map_reverse cell true
          rewrite [Matrix2.Invertible.identity_mul, inverse]
          exact (Matrix2.Invertible.inverse_product (by decide) _ _).symm

/-- Read one original prefix after a retained entering word, with its actual current face and crossing order.

Only the same original tail is traversed. The zero position retains the
supplied entering word; a successor appends its actual bounded crossing
before continuing into that same tail. These words index transport caches.
-/
@[expose] def prefixAtFrom {base current last : Fin faceCount}
    (remaining : Word common current last) (entering : Word common base current)
    (index : Fin (remaining.crossings.length + 1)) : (face : Fin faceCount) × Word common base face :=
  Fin.cases ⟨current, entering⟩
    (fun next => match remaining, next with
      | .nil _, next => Fin.elim0 next
      | .cons cell reversed tail, next =>
          prefixAtFrom tail (entering.append (.cons cell reversed (.nil _))) next) index

/-- The zero prefix is the same supplied entering word at its original current face. -/
theorem prefixAtFrom_zero {base current last : Fin faceCount}
    (remaining : Word common current last) (entering : Word common base current) :
    prefixAtFrom remaining entering ⟨0, Nat.zero_lt_succ _⟩ = ⟨current, entering⟩ := by
  cases remaining <;> rfl

/-- The successor prefix retains the same entering word, actual original crossing and original tail. -/
theorem prefixAtFrom_succ {base last : Fin faceCount} (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (tail : Word common (targetCorner (surface := surface) cell reversed).face last)
    (entering : Word common base (sourceCorner (surface := surface) cell reversed).face)
    (index : Fin (tail.crossings.length + 1)) :
    prefixAtFrom (.cons cell reversed tail) entering index.succ =
      prefixAtFrom tail (entering.append (.cons cell reversed (.nil _))) index := rfl

/-- Read an original word prefix from its same original initial face. -/
@[expose] def prefixAt {first last : Fin faceCount} (word : Word common first last)
    (index : Fin (word.crossings.length + 1)) : (face : Fin faceCount) × Word common first face :=
  prefixAtFrom word (.nil first) index

/-- Internal complete original-prefix equation. -/
private theorem prefixAt_eq {first last : Fin faceCount} (word : Word common first last)
    (index : Fin (word.crossings.length + 1)) :
    prefixAt word index = prefixAtFrom word (.nil first) index := rfl

/-- The prefix lookup retains its exact original word, initial face and finite crossing index. -/
theorem prefixAt_original {first last : Fin faceCount} (word : Word common first last)
    (index : Fin (word.crossings.length + 1)) :
    prefixAt word index = prefixAtFrom word (.nil first) index := prefixAt_eq word index

/-- The original zero prefix is the empty word at the same original first face. -/
theorem prefixAt_zero {first last : Fin faceCount} (word : Word common first last) :
    prefixAt word ⟨0, Nat.zero_lt_succ _⟩ = ⟨first, .nil first⟩ :=
  (prefixAt_original word ⟨0, Nat.zero_lt_succ _⟩).trans (prefixAtFrom_zero word (.nil first))

/-- The final accumulated prefix retains the original terminal face and exact entering-word concatenation. -/
theorem prefixAtFrom_last {base current last : Fin faceCount}
    (remaining : Word common current last) (entering : Word common base current) :
    prefixAtFrom remaining entering (Fin.last remaining.crossings.length) = ⟨last, entering.append remaining⟩ := by
  induction remaining generalizing base with
  | nil face =>
      exact (prefixAtFrom_zero (.nil face) entering).trans
        (congrArg (fun word : Word common base face => (⟨face, word⟩ :
          (endpoint : Fin faceCount) × Word common base endpoint)) (Word.append_nil entering).symm)
  | cons cell reversed tail retained =>
      change prefixAtFrom tail (entering.append (.cons cell reversed (.nil _)))
        (Fin.last tail.crossings.length) = _
      exact (retained (entering.append (.cons cell reversed (.nil _)))).trans
        (congrArg (fun word => (⟨_, word⟩ : (endpoint : Fin faceCount) × Word common base endpoint))
          (Word.append_assoc entering (.cons cell reversed (.nil _)) tail))

/-- The complete terminal prefix is the same original word at its original last face. -/
theorem prefixAt_last {first last : Fin faceCount} (word : Word common first last) :
    prefixAt word (Fin.last word.crossings.length) = ⟨last, word⟩ :=
  (prefixAt_original word _).trans (prefixAtFrom_last word (.nil first))

end Word

namespace Word

/-- View the same original manifold word in the shared face-endpoint word representation. -/
@[expose] def toFaceWord : {first last : Fin faceCount} → Word common first last →
    FaceWord common (fun cell reversed => (sourceCorner (surface := surface) cell reversed).face) first last
  | _, _, .nil face => .nil face
  | _, _, .cons cell reversed tail => .cons cell reversed (toFaceWord tail)

/-- Restore a manifold word from the shared representation with its same incidence and parameter. -/
@[expose] def ofFaceWord : {first last : Fin faceCount} →
    FaceWord common (fun cell reversed => (sourceCorner (surface := surface) cell reversed).face) first last →
    Word common first last
  | _, _, .nil face => .nil face
  | _, _, .cons cell reversed tail => .cons cell reversed (ofFaceWord tail)

/-- The shared view keeps every original signed cell in crossing order. -/
theorem toFaceWord_crossings {first last : Fin faceCount} (word : Word common first last) :
    word.toFaceWord.crossings = word.crossings := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained => exact congrArg (List.cons (cell, reversed)) retained

/-- Restoring the shared view recovers the same original manifold word. -/
theorem ofFaceWord_toFaceWord {first last : Fin faceCount} (word : Word common first last) :
    ofFaceWord word.toFaceWord = word := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained => exact congrArg (Word.cons cell reversed) retained

/-- Viewing a restored word recovers the same shared face word. -/
theorem toFaceWord_ofFaceWord {first last : Fin faceCount}
    (word : FaceWord common (fun cell reversed => (sourceCorner (surface := surface) cell reversed).face) first last) :
    (ofFaceWord word).toFaceWord = word := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained => exact congrArg (FaceWord.cons cell reversed) retained

/-- The shared view preserves concatenation at the same original intermediate face. -/
theorem toFaceWord_append {first middle last : Fin faceCount} (left : Word common first middle)
    (right : Word common middle last) :
    (left.append right).toFaceWord = left.toFaceWord.append right.toFaceWord := by
  apply FaceWord.ext_crossings
  rewrite [toFaceWord_crossings, crossings_append, FaceWord.crossings_append,
    toFaceWord_crossings, toFaceWord_crossings]
  rfl

/-- The shared view preserves reversal of each original cell and its order. -/
theorem toFaceWord_reverse {first last : Fin faceCount} (word : Word common first last) :
    word.reverse.toFaceWord = word.toFaceWord.reverse := by
  apply FaceWord.ext_crossings
  rewrite [toFaceWord_crossings, crossings_reverse, FaceWord.crossings_reverse, toFaceWord_crossings]
  rfl

end Word

/-- A cached actual isometry along the same original ordered cell word.

The word and seam bank remain indices. The computed matrix is stored once;
its source and target are the original endpoint charts, and its parameter
map agrees with the same original endpoint entries of the common bank. -/
abbrev Transport (bank : Bank common) {first last : Fin faceCount} (word : Word common first last) :=
  Gram.Isometry.Cached (inputs first).form (inputs last).form (word.matrix bank) (common.between first last)

namespace Transport

/-- Change only the displayed endpoint indices while retaining the same original word and computed transport. -/
@[expose] def cast (bank : Bank common) {first last otherFirst otherLast : Fin faceCount}
    {word : Word common first last} (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (retained : Transport bank word) : Transport bank (word.cast first_eq last_eq) := by
  cases first_eq
  cases last_eq
  exact retained

/-- Endpoint equality transport keeps the actual retained matrix cache literally. -/
theorem cast_map (bank : Bank common) {first last otherFirst otherLast : Fin faceCount}
    {word : Word common first last} (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (retained : Transport bank word) : (retained.cast bank first_eq last_eq).map = retained.map := by
  cases first_eq
  cases last_eq
  rfl

/-- Adopt one actual cached crossing map directly for its same original one-cell word. -/
@[expose] def crossing (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    Transport bank (.cons cell reversed (.nil (targetCorner (surface := surface) cell reversed).face)) :=
  { map := bank.map cell reversed
    map_eq := (Matrix2.Invertible.identity_mul (by decide) (bank.map cell reversed)).symm
    isometry := bank.isometry cell reversed
    parameterMap_eq := bank.parameterMap_eq cell reversed }

/-- Construct the identity transport at the original face while retaining its actual empty word. -/
@[expose] def empty (bank : Bank common) (face : Fin faceCount) : Transport bank (.nil face) :=
  let map : Matrix2.Invertible Rational := Matrix2.Invertible.identity (by decide)
  let isometry := Gram.Isometry.identity (inputs face).form map rfl
  ⟨map, rfl, isometry, (Gram.Isometry.parameterMap_identity (inputs face).form map rfl).trans
    (common.between_self face).symm⟩

/-- Prepend an original crossing using its same cached matrix and the already retained tail transport. -/
@[expose] def prepend (bank : Bank common) (cell : Fin owner.internalEdges.length) (reversed : Bool)
    {last : Fin faceCount} {tail : Word common (targetCorner (surface := surface) cell reversed).face last}
    (retained : Transport bank tail) : Transport bank (.cons cell reversed tail) :=
  let map := Matrix2.Invertible.mul retained.map (bank.map cell reversed)
  let isometry := (bank.isometry cell reversed).compose retained.isometry map rfl
  { map := map
    map_eq := congrArg (fun tailMap => Matrix2.Invertible.mul tailMap (bank.map cell reversed)) retained.map_eq
    isometry := isometry
    parameterMap_eq := by
      rewrite [Gram.Isometry.parameterMap_compose, bank.parameterMap_eq, retained.parameterMap_eq]
      exact common.between_compose _ _ _ }

/-- Construct an actual original-word transport from cached crossings, using each retained tail product once. -/
@[expose] def ofWord (bank : Bank common) : {first last : Fin faceCount} → (word : Word common first last) →
    Transport bank word
  | _, _, .nil face => empty bank face
  | _, _, .cons cell reversed tail =>
      let retained := ofWord bank tail
      prepend bank cell reversed retained

/-- Concatenate two retained original transports by multiplying only their stored matrix products. -/
@[expose] def append (bank : Bank common) {first middle last : Fin faceCount}
    {left : Word common first middle} {right : Word common middle last}
    (source : Transport bank left) (target : Transport bank right) : Transport bank (left.append right) :=
  let map := Matrix2.Invertible.mul target.map source.map
  let isometry := source.isometry.compose target.isometry map rfl
  { map := map
    map_eq := (congrArg₂ Matrix2.Invertible.mul target.map_eq source.map_eq).trans
      (left.matrix_append bank right).symm
    isometry := isometry
    parameterMap_eq := by
      rewrite [Gram.Isometry.parameterMap_compose, source.parameterMap_eq, target.parameterMap_eq]
      exact common.between_compose _ _ _ }

/-- Reverse a retained original-word transport using its computed inverse once and its actual reversed word. -/
@[expose] def reverse (bank : Bank common) {first last : Fin faceCount} {word : Word common first last}
    (retained : Transport bank word) : Transport bank word.reverse :=
  let map := retained.map.inverse
  let isometry := retained.isometry.inverse map rfl
  { map := map
    map_eq := (congrArg Matrix2.Invertible.inverse retained.map_eq).trans (word.matrix_reverse bank).symm
    isometry := isometry
    parameterMap_eq := by
      rewrite [Gram.Isometry.parameterMap_inverse, retained.parameterMap_eq]
      exact common.between_inverse _ _ }

/-- Every actual original-word transport preserves pairing on its same endpoint charts. -/
theorem pairing (bank : Bank common) {first last : Fin faceCount} {word : Word common first last}
    (retained : Transport bank word) (left right : Point Rational) :
    (inputs last).form.pairing (transform retained.map.matrix left) (transform retained.map.matrix right) =
      (inputs first).form.pairing left right := retained.isometry.pairing left right

/-- A closed original word has unit determinant factor on its retained actual holonomy matrix. -/
theorem loop_factor (bank : Bank common) {face : Fin faceCount} {word : Word common face face}
    (retained : Transport bank word) : retained.isometry.factor = 1 :=
  (congrArg (fun change => change.factor) retained.parameterMap_eq).trans
    (congrArg (fun change => change.factor) (common.between_self face))

section Prefixes

variable (bank : Bank common)

/-- Exact transport field types for all original prefixes after the supplied entering word. -/
@[expose] def PrefixesFrom {base current last : Fin faceCount}
    (remaining : Word common current last) (entering : Word common base current) :=
  DependentVector (fun index : Fin (remaining.crossings.length + 1) =>
    Transport bank (Word.prefixAtFrom remaining entering index).2)

/-- Exact supplied optional caches for the noninitial prefixes of the same original tail. -/
@[expose] def PrefixTailCaches {base current last : Fin faceCount}
    (remaining : Word common current last) (entering : Word common base current) :=
  (index : Fin remaining.crossings.length) →
    Option (Transport bank (Word.prefixAtFrom remaining entering index.succ).2)

/-- Adopt an original prefix-indexed cache at its exact original word and endpoint.

The supplied sigma equality changes only its correctness-bearing indices;
the complete retained map and isometry are returned without reconstruction.
-/
def fromPrefix {first last : Fin faceCount}
    (entry : (face : Fin faceCount) × Word common first face) (word : Word common first last)
    (same : entry = ⟨last, word⟩) (actual : Transport bank entry.2) : Transport bank word := by
  cases same
  exact actual

/-- Exact index adoption preserves every field of the same supplied original transport. -/
private theorem fromPrefix_retained {first last : Fin faceCount}
    (entry : (face : Fin faceCount) × Word common first face) (word : Word common first last)
    (same : entry = ⟨last, word⟩) (actual : Transport bank entry.2) :
    HEq (fromPrefix bank entry word same actual) actual := by
  cases same
  rfl

/-- Original prefix adoption retains the complete supplied transport, including its cached inverse witnesses. -/
theorem fromPrefix_original {first last : Fin faceCount}
    (entry : (face : Fin faceCount) × Word common first face) (word : Word common first last)
    (same : entry = ⟨last, word⟩) (actual : Transport bank entry.2) :
    HEq (fromPrefix bank entry word same actual) actual := fromPrefix_retained bank entry word same actual

/-- Materialize only missing transports while the original prefix word remains a delayed correctness index.

The supplied word thunk is never forced by the runtime transport branch.
Supplied entries return their exact caches; absent entries append one cached
crossing to the actual chosen previous transport, without rebuilding words.
-/
def prefixesFrom {base : Fin faceCount} : {current last : Fin faceCount} →
    (remaining : Word common current last) → (entering : Unit → Word common base current) →
    Transport bank (entering ()) → PrefixTailCaches bank remaining (entering ()) →
    PrefixesFrom bank remaining (entering ())
  | _, _, .nil _, _, actual, _ => .cons actual .nil
  | _, _, .cons cell reversed tail, entering, actual, supplied =>
      let next := match supplied ⟨0, Nat.zero_lt_succ _⟩ with
        | some cached => fromPrefix bank _ _
            ((Word.prefixAtFrom_succ cell reversed tail (entering ()) ⟨0, Nat.zero_lt_succ _⟩).trans
              (Word.prefixAtFrom_zero tail ((entering ()).append (.cons cell reversed (.nil _))))) cached
        | none => actual.append bank (crossing bank cell reversed)
      .cons actual
        (prefixesFrom tail (fun _ => (entering ()).append (.cons cell reversed (.nil _))) next
          (fun index => supplied index.succ))

/-- Every original prefix bank has its actual word and first/current faces as correctness-bearing indices. -/
@[expose] def Prefixes {first last : Fin faceCount} (word : Word common first last) :=
  PrefixesFrom bank word (.nil first)

/-- Exact optional per-prefix transport inputs for one same original word. -/
@[expose] def PrefixCaches {first last : Fin faceCount} (word : Word common first last) :=
  (index : Fin (word.crossings.length + 1)) → Option (Transport bank (Word.prefixAt word index).2)

/-- Adopt a complete supplied prefix bank before constructing any missing original transport.

When no whole bank is supplied, the original first-face cache is adopted
or constructed once. The structural accumulator then adopts each supplied
prefix or appends one genuine cached crossing, without replaying old words,
frames, inverses, endpoint normalizations or scanners.
-/
def prefixes {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) (cached : Option (Prefixes bank word)) : Prefixes bank word :=
  match cached with
  | some saved => saved
  | none =>
      let initial := match supplied ⟨0, Nat.zero_lt_succ _⟩ with
        | some saved => fromPrefix bank _ (.nil first) (Word.prefixAt_zero word) saved
        | none => empty bank first
      prefixesFrom bank word (fun _ => .nil first) initial (fun index => supplied index.succ)

/-- Internal exact equality transport of an original cached transport to its entering index. -/
private def atPrefix {first last : Fin faceCount}
    (entry : (face : Fin faceCount) × Word common first face) (word : Word common first last)
    (same : entry = ⟨last, word⟩) (actual : Transport bank word) : Transport bank entry.2 := by
  cases same
  exact actual

/-- The entering-index transport retains the complete original supplied cache. -/
private theorem atPrefix_retained {first last : Fin faceCount}
    (entry : (face : Fin faceCount) × Word common first face) (word : Word common first last)
    (same : entry = ⟨last, word⟩) (actual : Transport bank word) :
    HEq (atPrefix bank entry word same actual) actual := by
  cases same
  rfl

/-- Adopt the same original whole-word transport as its exact terminal entering without rebuilding its map. -/
def atPrefixLast {first last : Fin faceCount} (word : Word common first last) (actual : Transport bank word) :
    Transport bank (Word.prefixAt word (Fin.last word.crossings.length)).2 :=
  atPrefix bank _ word (Word.prefixAt_last word) actual

/-- Terminal prefix adoption retains every field of the same original whole-word transport. -/
theorem atPrefixLast_original {first last : Fin faceCount} (word : Word common first last)
    (actual : Transport bank word) : HEq (atPrefixLast bank word actual) actual :=
  atPrefix_retained bank _ word (Word.prefixAt_last word) actual

/-- Internal complete empty-tail factory equation of the prefix accumulator. -/
private theorem prefixesFrom_nil_eq {base current : Fin faceCount} (entering : Unit → Word common base current)
    (actual : Transport bank (entering ())) (supplied : PrefixTailCaches bank (.nil current) (entering ())) :
    prefixesFrom bank (.nil current) entering actual supplied = .cons actual .nil := rfl

/-- An empty original tail returns its same supplied current prefix cache. -/
theorem prefixesFrom_nil {base current : Fin faceCount} (entering : Unit → Word common base current)
    (actual : Transport bank (entering ())) (supplied : PrefixTailCaches bank (.nil current) (entering ())) :
    prefixesFrom bank (.nil current) entering actual supplied = .cons actual .nil :=
  prefixesFrom_nil_eq bank entering actual supplied

/-- Complete internal successor factory equation, with missing work delayed until the absent-cache branch. -/
private theorem prefixesFrom_cons_eq {base last : Fin faceCount}
    (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (tail : Word common (targetCorner (surface := surface) cell reversed).face last)
    (entering : Unit → Word common base (sourceCorner (surface := surface) cell reversed).face)
    (actual : Transport bank (entering ()))
    (supplied : PrefixTailCaches bank (.cons cell reversed tail) (entering ())) :
    prefixesFrom bank (.cons cell reversed tail) entering actual supplied =
      .cons actual (prefixesFrom bank tail (fun _ => (entering ()).append (.cons cell reversed (.nil _)))
        (match supplied ⟨0, Nat.zero_lt_succ _⟩ with
         | some cached => fromPrefix bank _ _
            ((Word.prefixAtFrom_succ cell reversed tail (entering ()) ⟨0, Nat.zero_lt_succ _⟩).trans
              (Word.prefixAtFrom_zero tail ((entering ()).append (.cons cell reversed (.nil _))))) cached
         | none => actual.append bank (crossing bank cell reversed))
        (fun index => supplied index.succ)) := rfl

/-- Each successor retains its chosen previous prefix, original cell/tail and delayed cache branch. -/
theorem prefixesFrom_cons {base last : Fin faceCount}
    (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (tail : Word common (targetCorner (surface := surface) cell reversed).face last)
    (entering : Unit → Word common base (sourceCorner (surface := surface) cell reversed).face)
    (actual : Transport bank (entering ()))
    (supplied : PrefixTailCaches bank (.cons cell reversed tail) (entering ())) :
    prefixesFrom bank (.cons cell reversed tail) entering actual supplied =
      .cons actual (prefixesFrom bank tail (fun _ => (entering ()).append (.cons cell reversed (.nil _)))
        (match supplied ⟨0, Nat.zero_lt_succ _⟩ with
         | some cached => fromPrefix bank _ _
            ((Word.prefixAtFrom_succ cell reversed tail (entering ()) ⟨0, Nat.zero_lt_succ _⟩).trans
              (Word.prefixAtFrom_zero tail ((entering ()).append (.cons cell reversed (.nil _))))) cached
         | none => actual.append bank (crossing bank cell reversed))
        (fun index => supplied index.succ)) :=
  prefixesFrom_cons_eq bank cell reversed tail entering actual supplied

/-- The initial lookup retains the complete supplied original current-prefix cache. -/
theorem prefixesFrom_initial {base current last : Fin faceCount}
    (remaining : Word common current last) (entering : Unit → Word common base current)
    (actual : Transport bank (entering ())) (supplied : PrefixTailCaches bank remaining (entering ())) :
    HEq ((prefixesFrom bank remaining entering actual supplied).get ⟨0, Nat.zero_lt_succ _⟩) actual := by
  cases remaining <;> rfl

/-- Internal complete supplied-or-missing whole-bank factory equation. -/
private theorem prefixes_eq {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) (cached : Option (Prefixes bank word)) :
    prefixes bank word supplied cached =
      (match cached with
       | some saved => saved
       | none =>
           let initial := match supplied ⟨0, Nat.zero_lt_succ _⟩ with
             | some saved => fromPrefix bank _ (.nil first) (Word.prefixAt_zero word) saved
             | none => empty bank first
           prefixesFrom bank word (fun _ => .nil first) initial (fun index => supplied index.succ)) := rfl

/-- The complete entering-bank factory retains the original word, supplied caches and exact delayed missing branch. -/
theorem prefixes_original {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) (cached : Option (Prefixes bank word)) :
    prefixes bank word supplied cached =
      (match cached with
       | some saved => saved
       | none =>
           let initial := match supplied ⟨0, Nat.zero_lt_succ _⟩ with
             | some saved => fromPrefix bank _ (.nil first) (Word.prefixAt_zero word) saved
             | none => empty bank first
           prefixesFrom bank word (fun _ => .nil first) initial (fun index => supplied index.succ)) :=
  prefixes_eq bank word supplied cached

/-- Whole-bank adoption returns the same supplied complete bank before querying any per-entry cache. -/
private theorem prefixes_some_eq {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) (cached : Prefixes bank word) :
    prefixes bank word supplied (some cached) = cached := rfl

/-- The public constructor branch retains the exact supplied cache and delayed fallback. -/
theorem prefixes_some {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) (cached : Prefixes bank word) :
    prefixes bank word supplied (some cached) = cached :=
  prefixes_some_eq bank word supplied cached

/-- Without a supplied whole bank, the original zero cache and original tail feed the one actual accumulator. -/
private theorem prefixes_none_eq {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) :
    prefixes bank word supplied none =
      prefixesFrom bank word (fun _ => .nil first)
        (match supplied ⟨0, Nat.zero_lt_succ _⟩ with
         | some saved => fromPrefix bank _ (.nil first) (Word.prefixAt_zero word) saved
         | none => empty bank first)
        (fun index => supplied index.succ) := rfl

/-- The public constructor branch retains the exact supplied cache and delayed fallback. -/
theorem prefixes_none {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) :
    prefixes bank word supplied none =
      prefixesFrom bank word (fun _ => .nil first)
        (match supplied ⟨0, Nat.zero_lt_succ _⟩ with
         | some saved => fromPrefix bank _ (.nil first) (Word.prefixAt_zero word) saved
         | none => empty bank first)
        (fun index => supplied index.succ) :=
  prefixes_none_eq bank word supplied

/-- Internal lookup of the actual retained tail of one original prefix step. -/
private theorem prefixesFrom_tail {base last : Fin faceCount}
    (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (tail : Word common (targetCorner (surface := surface) cell reversed).face last)
    (entering : Unit → Word common base (sourceCorner (surface := surface) cell reversed).face)
    (actual : Transport bank (entering ())) (supplied : PrefixTailCaches bank (.cons cell reversed tail) (entering ()))
    (index : Fin (tail.crossings.length + 1)) :
    HEq ((prefixesFrom bank (.cons cell reversed tail) entering actual supplied).get index.succ)
      ((prefixesFrom bank tail (fun _ => (entering ()).append (.cons cell reversed (.nil _)))
        (match supplied ⟨0, Nat.zero_lt_succ _⟩ with
         | some cached => fromPrefix bank _ _
            ((Word.prefixAtFrom_succ cell reversed tail (entering ()) ⟨0, Nat.zero_lt_succ _⟩).trans
              (Word.prefixAtFrom_zero tail ((entering ()).append (.cons cell reversed (.nil _))))) cached
         | none => actual.append bank (crossing bank cell reversed))
        (fun next => supplied next.succ)).get index) := by
  rcases index with ⟨index, bound⟩
  rfl

/-- Every supplied noninitial prefix is the exact cache stored at that original finite position.

The proof follows the original tail and the stored dependent-vector spine.
An adopted successor is carried unchanged even when the following cache is
absent; no equality of matrix readings substitutes for complete retention.
-/
theorem prefixesFrom_supplied {base current last : Fin faceCount}
    (remaining : Word common current last) (entering : Unit → Word common base current)
    (actual : Transport bank (entering ())) (supplied : PrefixTailCaches bank remaining (entering ())) :
    ∀ (index : Fin remaining.crossings.length)
      (saved : Transport bank (Word.prefixAtFrom remaining (entering ()) index.succ).2),
      supplied index = some saved →
      HEq ((prefixesFrom bank remaining entering actual supplied).get index.succ) saved := by
  induction remaining generalizing base with
  | nil face => intro index; exact Fin.elim0 index
  | cons cell reversed tail retained =>
      intro index
      rcases index with ⟨index, bound⟩
      cases index with
      | zero =>
          intro saved same
          have bridge := prefixesFrom_tail bank cell reversed tail entering actual supplied
            ⟨0, Nat.zero_lt_succ _⟩
          have head := prefixesFrom_initial bank tail (fun _ => (entering ()).append (.cons cell reversed (.nil _)))
            (match supplied ⟨0, Nat.zero_lt_succ _⟩ with
         | some cached => fromPrefix bank _ _
            ((Word.prefixAtFrom_succ cell reversed tail (entering ()) ⟨0, Nat.zero_lt_succ _⟩).trans
              (Word.prefixAtFrom_zero tail ((entering ()).append (.cons cell reversed (.nil _))))) cached
         | none => actual.append bank (crossing bank cell reversed))
            (fun index => supplied index.succ)
          rewrite [same] at bridge head
          exact bridge.trans (head.trans (fromPrefix_original bank _ _ _ saved))
      | succ index =>
          intro saved same
          have head := prefixesFrom_tail bank cell reversed tail entering actual supplied
            (Fin.succ ⟨index, Nat.lt_of_succ_lt_succ bound⟩)
          cases selected : supplied ⟨0, Nat.zero_lt_succ _⟩ with
          | none =>
              rewrite [selected] at head
              exact head.trans (retained (fun _ => (entering ()).append (.cons cell reversed (.nil _)))
                (actual.append bank (crossing bank cell reversed))
                (fun next => supplied next.succ) ⟨index, Nat.lt_of_succ_lt_succ bound⟩ saved same)
          | some next =>
              rewrite [selected] at head
              exact head.trans (retained (fun _ => (entering ()).append (.cons cell reversed (.nil _)))
                (fromPrefix bank _ _
                  ((Word.prefixAtFrom_succ cell reversed tail (entering ()) ⟨0, Nat.zero_lt_succ _⟩).trans
                    (Word.prefixAtFrom_zero tail ((entering ()).append (.cons cell reversed (.nil _))))) next)
                (fun later => supplied later.succ) ⟨index, Nat.lt_of_succ_lt_succ bound⟩ saved same)

/-- An absent immediate successor appends only the same chosen previous cache and original crossing. -/
theorem prefixesFrom_missing {base last : Fin faceCount}
    (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (tail : Word common (targetCorner (surface := surface) cell reversed).face last)
    (entering : Unit → Word common base (sourceCorner (surface := surface) cell reversed).face)
    (actual : Transport bank (entering ())) (supplied : PrefixTailCaches bank (.cons cell reversed tail) (entering ()))
    (absent : supplied ⟨0, Nat.zero_lt_succ _⟩ = none) :
    HEq ((prefixesFrom bank (.cons cell reversed tail) entering actual supplied).get (Fin.succ ⟨0, Nat.zero_lt_succ _⟩))
      (actual.append bank (crossing bank cell reversed)) := by
  have bridge := prefixesFrom_tail bank cell reversed tail entering actual supplied
    ⟨0, Nat.zero_lt_succ _⟩
  have head := prefixesFrom_initial bank tail (fun _ => (entering ()).append (.cons cell reversed (.nil _)))
    (match supplied ⟨0, Nat.zero_lt_succ _⟩ with
         | some cached => fromPrefix bank _ _
            ((Word.prefixAtFrom_succ cell reversed tail (entering ()) ⟨0, Nat.zero_lt_succ _⟩).trans
              (Word.prefixAtFrom_zero tail ((entering ()).append (.cons cell reversed (.nil _))))) cached
         | none => actual.append bank (crossing bank cell reversed))
    (fun index => supplied index.succ)
  rewrite [absent] at bridge head
  exact bridge.trans head

/-- A supplied initial prefix is retained as the complete first cache when the whole bank is absent. -/
theorem prefixes_initial {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) (saved : Transport bank (Word.prefixAt word ⟨0, Nat.zero_lt_succ _⟩).2)
    (present : supplied ⟨0, Nat.zero_lt_succ _⟩ = some saved) :
    HEq ((prefixes bank word supplied none).get ⟨0, Nat.zero_lt_succ _⟩) saved := by
  rewrite [prefixes_none, present]
  have head := prefixesFrom_initial bank word (fun _ => .nil first)
    (match supplied ⟨0, Nat.zero_lt_succ _⟩ with
     | some cached => fromPrefix bank _ (.nil first) (Word.prefixAt_zero word) cached
     | none => empty bank first)
    (fun index => supplied index.succ)
  rewrite [present] at head
  exact head.trans (fromPrefix_original bank _ _ _ saved)

/-- The absent whole-bank branch adopts every supplied noninitial prefix at its exact original index. -/
theorem prefixes_supplied {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) (index : Fin word.crossings.length)
    (saved : Transport bank (Word.prefixAt word index.succ).2)
    (present : supplied index.succ = some saved) :
    HEq ((prefixes bank word supplied none).get index.succ) saved :=
  prefixesFrom_supplied bank word (fun _ => .nil first)
    (match supplied ⟨0, Nat.zero_lt_succ _⟩ with
     | some cached => fromPrefix bank _ (.nil first) (Word.prefixAt_zero word) cached
     | none => empty bank first)
    (fun next => supplied next.succ) index saved present

/-- Every supplied original prefix is stored at the same finite position when no whole bank is supplied. -/
theorem prefixes_retained {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) (index : Fin (word.crossings.length + 1))
    (saved : Transport bank (Word.prefixAt word index).2) (present : supplied index = some saved) :
    HEq ((prefixes bank word supplied none).get index) saved := by
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => exact prefixes_initial bank word supplied saved present
  | succ index =>
      exact prefixes_supplied bank word supplied ⟨index, Nat.lt_of_succ_lt_succ bound⟩ saved present

/-- The original terminal whole-word cache is retained through the exact last-prefix identity.

The supplied occurrence remains the same original transport, not another
product with equal coefficients. The constructor's last optional entry
bypasses the missing append, and its endpoint/word cast is erased.
-/
theorem prefixes_last {first last : Fin faceCount} (word : Word common first last)
    (supplied : PrefixCaches bank word) (actual : Transport bank word)
    (present : supplied (Fin.last word.crossings.length) = some (atPrefixLast bank word actual)) :
    HEq ((prefixes bank word supplied none).get (Fin.last word.crossings.length)) actual :=
  (prefixes_retained bank word supplied _ (atPrefixLast bank word actual) present).trans
    (atPrefixLast_original bank word actual)

end Prefixes

end Transport

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {surface : Manifold gluing orders} {inputs chartInputs : VectorData FaceData faceCount}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}
  {matrices : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector fun index => Gram.Isometry (inputs index).form (chartInputs index).form
    (matrices index)} {shifts : VectorData (Point Rational) faceCount}

namespace Bank

/-- Both actual retained crossing orientations obey the physical chart conjugation law.

Forward maps use their same genuine source/target seam frames. Reverse
maps read their independently retained original inverse caches, then the
same original inverse laws derive the reversed conjugation. No new seam,
inverse, path scan or crossing normalization is constructed here.
-/
theorem rechart_map (source : Bank common)
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (target : Bank (common.rechart comparison)) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    target.map cell reversed = Matrix2.Invertible.mul
      (Matrix2.Invertible.mul (matrices (targetCorner (surface := surface) cell reversed).face)
        (source.map cell reversed)) (matrices (sourceCorner (surface := surface) cell reversed).face).inverse := by
  have forward := Seam.rechart_map common comparison (source.seams.get cell) (target.seams.get cell)
  change target.map cell false = Matrix2.Invertible.mul
    (Matrix2.Invertible.mul (matrices (targetCorner (surface := surface) cell false).face)
      (source.map cell false)) (matrices (sourceCorner (surface := surface) cell false).face).inverse at forward
  cases reversed with
  | false => exact forward
  | true =>
      have targetInverse : target.map cell true = (target.map cell false).inverse := target.map_reverse cell false
      have sourceInverse : source.map cell true = (source.map cell false).inverse := source.map_reverse cell false
      rewrite [targetInverse, forward,
        Matrix2.Invertible.inverse_product (by decide), Matrix2.Invertible.inverse_product (by decide),
        Matrix2.Invertible.inverse_inverse, sourceInverse]
      exact (Matrix2.Invertible.mul_assoc _ _ _).symm

end Bank

namespace Word

/-- Transport the same ordered physical cells and orientations into the actual recharted face bank.

Only the original word spine is traversed. Its exact original cells,
orientations and face endpoints remain unchanged; all frame, inverse,
transition and scanner data are supplied separately by the retained banks.
-/
def rechart (comparison : Realization.Isometry realization chartInputs matrices changes shifts) :
    {first last : Fin faceCount} → Word common first last → Word (common.rechart comparison) first last
  | _, _, .nil face => .nil face
  | _, _, .cons cell reversed tail => .cons cell reversed (rechart comparison tail)

/-- The recharted original word keeps every same signed crossing in its original order and multiplicity. -/
theorem rechart_crossings (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    {first last : Fin faceCount} (word : Word common first last) :
    (word.rechart comparison).crossings = word.crossings := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained => exact congrArg (List.cons (cell, reversed)) retained

/-- Genuine per-cell chart geometry telescopes the same original word's actual matrix products.

The source and target banks retain every supplied forward and reverse cache.
Only the adjacent original intermediate chart matrices cancel. The full
original cell order and endpoint chart maps remain; no equality of winding,
raw cut counts or path lifts is inferred from this matrix identity.
-/
theorem rechart_matrix (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (source : Bank common) (target : Bank (common.rechart comparison))
    {first last : Fin faceCount} (word : Word common first last) :
    (word.rechart comparison).matrix target = Matrix2.Invertible.mul
      (Matrix2.Invertible.mul (matrices last) (word.matrix source)) (matrices first).inverse := by
  induction word with
  | nil face =>
      change Matrix2.Invertible.identity (by decide) = Matrix2.Invertible.mul
        (Matrix2.Invertible.mul (matrices face) (Matrix2.Invertible.identity (by decide)))
          (matrices face).inverse
      exact ((congrArg (fun map => Matrix2.Invertible.mul map (matrices face).inverse)
        (Matrix2.Invertible.mul_identity (by decide) (matrices face))).trans
          (Matrix2.Invertible.mul_inverse (by decide) (matrices face))).symm
  | @cons cell reversed last tail retained =>
      change Matrix2.Invertible.mul ((tail.rechart comparison).matrix target) (target.map cell reversed) = _
      rewrite [retained, source.rechart_map comparison target cell reversed]
      calc
        _ = Matrix2.Invertible.mul
            (Matrix2.Invertible.mul (matrices last) (tail.matrix source))
            (Matrix2.Invertible.mul
              (Matrix2.Invertible.mul
                (matrices (targetCorner (surface := surface) cell reversed).face).inverse
                (matrices (targetCorner (surface := surface) cell reversed).face))
              (Matrix2.Invertible.mul (source.map cell reversed)
                (matrices (sourceCorner (surface := surface) cell reversed).face).inverse)) := by
          repeat rewrite [Matrix2.Invertible.mul_assoc]
          rfl
        _ = _ := by
          rewrite [Matrix2.Invertible.inverse_mul (by decide), Matrix2.Invertible.identity_mul]
          dsimp only [matrix]
          repeat rewrite [Matrix2.Invertible.mul_assoc]
          rfl

/-- Recharting the empty original word keeps its retained endpoint and empty occurrence list. -/
theorem rechart_nil (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (face : Fin faceCount) : (Word.nil (common := common) face).rechart comparison = .nil face :=
  Eq.trans (by rfl) (Eq.refl _)

/-- Same-chart transport preserves exact concatenation of the two retained ordered cell words. -/
theorem rechart_append (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    {first middle last : Fin faceCount} (left : Word common first middle) (right : Word common middle last) :
    (left.append right).rechart comparison = (left.rechart comparison).append (right.rechart comparison) := by
  induction left with
  | nil face => rfl
  | cons cell reversed tail retained => exact congrArg (Word.cons cell reversed) (retained right)

/-- Same-chart transport preserves the original exact reversed word and every reversed occurrence. -/
theorem rechart_reverse (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    {first last : Fin faceCount} (word : Word common first last) :
    word.reverse.rechart comparison = (word.rechart comparison).reverse := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
      cases reversed with
      | false =>
          change (tail.reverse.append (.cons cell true (.nil _))).rechart comparison = _
          rewrite (config := {transparency := .default}) [rechart_append, retained]
          rfl
      | true =>
          change (tail.reverse.append (.cons cell false (.nil _))).rechart comparison = _
          rewrite (config := {transparency := .default}) [rechart_append, retained]
          rfl

/-- Recharting retains the same actual leading cell, orientation and cached tail word. -/
theorem rechart_cons (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (cell : Fin owner.internalEdges.length) (reversed : Bool) {last : Fin faceCount}
    (tail : Word common (targetCorner (surface := surface) cell reversed).face last) :
    (Word.cons cell reversed tail).rechart comparison = Word.cons cell reversed (tail.rechart comparison) :=
  Eq.trans (by rfl) (Eq.refl _)

/-- Recharting retains exact endpoint transports of the same original word. -/
theorem rechart_cast (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    {first last otherFirst otherLast : Fin faceCount} (first_eq : first = otherFirst) (last_eq : last = otherLast)
    (word : Word common first last) :
    (word.cast first_eq last_eq).rechart comparison = (word.rechart comparison).cast first_eq last_eq := by
  cases first_eq
  cases last_eq
  rfl

/-- Recharting preserves an actual based loop's same retained entering and return route. -/
theorem rechart_conjugate (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    {first last : Fin faceCount} (route : Word common first last) (loop : Word common last last) :
    (route.append (loop.append route.reverse)).rechart comparison =
      (route.rechart comparison).append ((loop.rechart comparison).append (route.rechart comparison).reverse) :=
  (rechart_append comparison route (loop.append route.reverse)).trans
    (congrArg (Word.append (route.rechart comparison))
      ((rechart_append comparison loop route.reverse).trans
        (congrArg (Word.append (loop.rechart comparison)) (rechart_reverse comparison route))))

end Word

namespace Transport

/-- Two retained whole transports read the actual conjugation derived from their same signed physical word.

Both complete products are supplied with their original banks and exact word
indices. Their own readbacks adopt the finite chart telescope; no matrix
product, transition inverse or path observation is executed by this proof.
-/
theorem rechart_map (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {first last : Fin faceCount} {word : Word common first last}
    (source : Transport sourceBank word) (target : Transport targetBank (word.rechart comparison)) :
    target.map = Matrix2.Invertible.mul
      (Matrix2.Invertible.mul (matrices last) source.map) (matrices first).inverse :=
  target.map_eq.trans ((word.rechart_matrix comparison sourceBank targetBank).trans
    (congrArg (fun map => Matrix2.Invertible.mul (Matrix2.Invertible.mul (matrices last) map)
      (matrices first).inverse) source.map_eq.symm))

/-- Adopt the same whole transport at a literally equal original word. -/
def castWord {bank : Bank common} {first last : Fin faceCount} {before after : Word common first last}
    (original : Transport bank before) (same : before = after) : Transport bank after := by
  cases same
  exact original

/-- Exact original word-index transport preserves the complete supplied transport cache. -/
theorem castWord_original {bank : Bank common} {first last : Fin faceCount} {before after : Word common first last}
    (actual : Transport bank before) (same : before = after) : HEq (actual.castWord same) actual := by
  cases same
  rfl

/-- Rechart a retained whole transport using the same supplied original entering inverse cache.

The actual inverse equation fixes its original endpoint matrix. The same
whole product and two cached chart products derive the target word and
parameter map; no second inverse or word product is constructed.
-/
def rechartOfInverse (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {first last : Fin faceCount} {word : Word common first last} (original : Transport sourceBank word)
    (firstInverse : Matrix2.Invertible Rational) (firstInverse_eq : firstInverse = (matrices first).inverse) :
    Transport targetBank (word.rechart comparison) :=
  let entering := (changes.get first).inverse firstInverse firstInverse_eq
  let exitProduct := Matrix2.Invertible.mul (matrices last) original.map
  let exiting := original.isometry.compose (changes.get last) exitProduct rfl
  let map := Matrix2.Invertible.mul exitProduct firstInverse
  let isometry := entering.compose exiting map rfl
  { map := map
    map_eq := (congrArg (fun inverse : Matrix2.Invertible Rational =>
      Matrix2.Invertible.mul exitProduct inverse) firstInverse_eq).trans
      ((word.rechart_matrix comparison sourceBank targetBank).trans
      (congrArg (fun product => Matrix2.Invertible.mul
        (Matrix2.Invertible.mul (matrices last) product) (matrices first).inverse) original.map_eq.symm)).symm
    isometry := isometry
    parameterMap_eq := by
      rewrite [Gram.Isometry.parameterMap_compose, Gram.Isometry.parameterMap_compose,
        Gram.Isometry.parameterMap_inverse, original.parameterMap_eq]
      apply Pair.ParameterMap.ext
      change (changes.get last).factor * (common.between first last).factor * (changes.get first).factor⁻¹ =
        ((common.rechart comparison).between first last).factor
      rewrite [common.between_factor, (common.rechart comparison).between_factor,
        common.rechart_factor comparison last, common.rechart_factor comparison first,
        Fraction.Field.inv_mul_direct]
      have reciprocal : ((changes.get last).factor⁻¹)⁻¹ = (changes.get last).factor := by
        apply Fraction.Field.mul_right_cancel_of_ne
          (changes.get last).parameterMap.inverse.nonzero
        exact (Fraction.Field.inv_mul_cancel _
          (changes.get last).parameterMap.inverse.nonzero).trans
          (Fraction.Field.mul_inv_cancel _ (changes.get last).positive.ne').symm
      rewrite [reciprocal]
      ring1 }

/-- Rechart the same cached whole-word transport using the supplied original endpoint chart maps.

The original whole product is consumed once. Its two chart products and
entering inverse are materialized outside any occurrence-producing function;
the target word and parameter map are derived from the actual seam bank.
-/
def rechart (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {first last : Fin faceCount} {word : Word common first last} (original : Transport sourceBank word) :
    Transport targetBank (word.rechart comparison) :=
  rechartOfInverse comparison sourceBank targetBank original (matrices first).inverse rfl

/-- The original rechart constructor delegates to the same branch with its actual entering inverse.

This exact constructor equation preserves the original operation while
allowing a retained inverse to be shared with later vector requests.
-/
theorem rechart_eq (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    (sourceBank : Bank common) (targetBank : Bank (common.rechart comparison))
    {first last : Fin faceCount} {word : Word common first last} (original : Transport sourceBank word) :
    original.rechart comparison sourceBank targetBank =
      original.rechartOfInverse comparison sourceBank targetBank (matrices first).inverse rfl :=
  Eq.trans (by rfl) (Eq.refl _)

/-- A fixed original seam word determines its entire cached transport.

The actual word fixes the matrix, and its original endpoint forms fix the
isometry's determinant and pullback caches. No path reading is asserted.
-/
theorem eq (left right : Transport bank word) : left = right := by
  cases left with
  | mk leftMap leftMap_eq leftIsometry leftParameter_eq =>
    cases right with
    | mk rightMap rightMap_eq rightIsometry rightParameter_eq =>
      have map : leftMap = rightMap := leftMap_eq.trans rightMap_eq.symm
      cases map
      have isometry : leftIsometry = rightIsometry := Gram.Isometry.eq leftIsometry rightIsometry
      cases isometry
      rfl

end Transport

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} (bank : Bank common)
  {first last : Fin faceCount} (word : Word common first last)

/-- Exact retained inverse transports for every prefix of the same original word. -/
@[expose] def InversePrefixes := DependentVector fun index : Fin (word.crossings.length + 1) =>
  Transport bank (Word.prefixAt word index).2.reverse

/-- Optional supplied inverse transports retain the original bounded prefix and reverse-word indices. -/
@[expose] def InversePrefixCaches := (index : Fin (word.crossings.length + 1)) →
  Option (Transport bank (Word.prefixAt word index).2.reverse)

/-- Adopt supplied inverse-prefix caches before constructing only missing inverses of the same forward bank.

A complete supplied bank is returned before any entry callback runs. With
no whole bank, each supplied inverse is adopted as its full original value;
only an absent entry computes the inverse of its retained forward transport.
No prefix, crossing map, frame or whole-word transport is replayed.
-/
def inversePrefixes (actual : Prefixes bank word) (supplied : InversePrefixCaches bank word)
    (cached : Option (InversePrefixes bank word)) : InversePrefixes bank word :=
  match cached with
  | some saved => saved
  | none => DependentVector.ofFn fun index => match supplied index with
    | some saved => saved
    | none => (actual.get index).reverse bank

/-- Internal complete factory equation of the retained inverse-prefix materializer. -/
private theorem inversePrefixes_eq (actual : Prefixes bank word) (supplied : InversePrefixCaches bank word)
    (cached : Option (InversePrefixes bank word)) : inversePrefixes bank word actual supplied cached =
    match cached with
    | some saved => saved
    | none => DependentVector.ofFn fun index => match supplied index with
      | some saved => saved
      | none => (actual.get index).reverse bank := rfl

/-- Read the complete original factory with the supplied-bank branch outside all missing-entry work. -/
theorem inversePrefixes_original (actual : Prefixes bank word) (supplied : InversePrefixCaches bank word)
    (cached : Option (InversePrefixes bank word)) : inversePrefixes bank word actual supplied cached =
    match cached with
    | some saved => saved
    | none => DependentVector.ofFn fun index => match supplied index with
      | some saved => saved
      | none => (actual.get index).reverse bank := inversePrefixes_eq bank word actual supplied cached

/-- Internal exact complete-bank adoption. -/
private theorem inversePrefixes_some_eq (actual : Prefixes bank word) (supplied : InversePrefixCaches bank word)
    (saved : InversePrefixes bank word) : inversePrefixes bank word actual supplied (some saved) = saved := rfl

/-- A complete supplied inverse bank is retained literally, before missing-entry callbacks or inverse construction. -/
theorem inversePrefixes_some (actual : Prefixes bank word) (supplied : InversePrefixCaches bank word)
    (saved : InversePrefixes bank word) : inversePrefixes bank word actual supplied (some saved) = saved :=
  inversePrefixes_some_eq bank word actual supplied saved

/-- Each materialized inverse entry reads its exact original Some/None branch. -/
theorem inversePrefixes_get (actual : Prefixes bank word) (supplied : InversePrefixCaches bank word)
    (index : Fin (word.crossings.length + 1)) :
    (inversePrefixes bank word actual supplied none).get index =
      match supplied index with
      | some saved => saved
      | none => (actual.get index).reverse bank := by
  rewrite [inversePrefixes_original, DependentVector.ofFn_get]
  rfl

/-- A supplied per-prefix inverse remains the complete same original transport. -/
theorem inversePrefixes_retained (actual : Prefixes bank word) (supplied : InversePrefixCaches bank word)
    (index : Fin (word.crossings.length + 1))
    (saved : Transport bank (Word.prefixAt word index).2.reverse) (present : supplied index = some saved) :
    (inversePrefixes bank word actual supplied none).get index = saved := by
  rewrite [inversePrefixes_get, present]
  rfl

/-- An absent prefix computes exactly one inverse of its selected retained forward transport. -/
theorem inversePrefixes_missing (actual : Prefixes bank word) (supplied : InversePrefixCaches bank word)
    (index : Fin (word.crossings.length + 1)) (absent : supplied index = none) :
    (inversePrefixes bank word actual supplied none).get index = (actual.get index).reverse bank := by
  rewrite [inversePrefixes_get, absent]
  rfl

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport

end
