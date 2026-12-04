module

public import Purelib.Topology.Surface.Triangulation.Contraction
import Purelib.Topology.Chain.PathBoundary

/-!
# Sewing adjacent original dual vertex cells

The shared original internal cell selects one actual occurrence in each
exhaustive closed link. Removing those two opposite occurrences computes
the outer boundary. Its contraction crosses the first complementary arc
and then the second original star. No boundary equality is an input.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Contraction.Adjacent

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.SignedWord (SignedGenerator)
open Purelib.Topology.Surface.Word.Vertices
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  (surface : Manifold gluing orders) (cell : Fin owner.internalEdges.length)
  (firstClosed : (orders (surface.incidence.corner (.interior cell false)).vertex).closed = true)
  (secondClosed : (orders (surface.incidence.corner (.interior cell true)).vertex).closed = true)

/-- The two crossed original vertex cells are distinct endpoints of the same original non-loop shared edge. -/
theorem vertices_ne : (surface.incidence.corner (.interior cell false)).vertex ≠
    (surface.incidence.corner (.interior cell true)).vertex := by
  intro same
  have endpoints := congrArg Stokes.OrientedEdge.start
    (surface.incidence.mate_edge _ _ (surface.incidence.mate_internal_corner cell false))
  exact Corner.edge_nonloop surface.incidence.distinctFaces _ (same.trans endpoints)

/-- Retain the actual positive star occurrence opposite the shared cell's first source slot. -/
@[expose] def firstOccurrence := starOccurrence surface cell false firstClosed

/-- Retain the actual positive star occurrence opposite the shared cell's second source slot. -/
@[expose] def secondOccurrence := starOccurrence surface cell true secondClosed

/-- Read the first star's complementary outer arc after removing its same selected shared-cell occurrence. -/
@[expose] def firstArc : List (SignedGenerator owner.internalEdges.length) :=
  (firstOccurrence surface cell firstClosed).after ++ (firstOccurrence surface cell firstClosed).before

/-- Read the second star's complementary outer arc after removing its opposite occurrence of that original cell. -/
@[expose] def secondArc : List (SignedGenerator owner.internalEdges.length) :=
  (secondOccurrence surface cell secondClosed).after ++ (secondOccurrence surface cell secondClosed).before

/-- Compute the ordered outer boundary from the two original complementary arcs at the shared original cell. -/
@[expose] def boundary : List (SignedGenerator owner.internalEdges.length) :=
  firstArc surface cell firstClosed ++ secondArc surface cell secondClosed

/-- Rotate the first actual star to its outer arc followed by its original selected shared-cell occurrence. -/
@[expose] def firstRotation : Selection.WordRotation
    (starWord surface (surface.incidence.corner (.interior cell false)).vertex firstClosed false)
    (firstArc surface cell firstClosed ++ [⟨cell, true⟩]) :=
  (firstOccurrence surface cell firstClosed).rotationLast

/-- Rotate the second actual star to start at its opposite shared-cell occurrence. -/
@[expose] def secondRotation : Selection.WordRotation
    (starWord surface (surface.incidence.corner (.interior cell true)).vertex secondClosed false)
    (⟨cell, false⟩ :: secondArc surface cell secondClosed) :=
  (secondOccurrence surface cell secondClosed).rotation

/-- The first rotated actual cell starts at the shared cell's original first cached face. -/
theorem first_anchor :
    (rotatedStar surface _ firstClosed false (firstRotation surface cell firstClosed)).anchor =
      (surface.incidence.corner (.interior cell false)).face := by
  have parts := WordVertexPath.split (firstArc surface cell firstClosed) [⟨cell, true⟩]
    (rotatedStar_path surface _ firstClosed false (firstRotation surface cell firstClosed))
  exact (WordVertexPath.single_finish parts.2).trans (surface.incidence.dualEdge_finish cell true)

/-- The second rotated actual cell starts at that same original first cached face. -/
theorem second_anchor :
    (rotatedStar surface _ secondClosed false (secondRotation surface cell secondClosed)).anchor =
      (surface.incidence.corner (.interior cell false)).face :=
  (WordVertexPath.head_start
    (rotatedStar_path surface _ secondClosed false (secondRotation surface cell secondClosed))).trans
      (surface.incidence.dualEdge_start cell false)

/-- The first complementary outer arc has a proper nonempty original occurrence list. -/
theorem firstArc_nonempty : firstArc surface cell firstClosed ≠ [] := by
  intro empty
  have path := rotatedStar_path surface _ firstClosed false (firstRotation surface cell firstClosed)
  have single : WordVertexPath.Path surface.incidence.dualEdge [⟨cell, true⟩]
      (rotatedStar surface _ firstClosed false (firstRotation surface cell firstClosed)).anchor
      (rotatedStar surface _ firstClosed false (firstRotation surface cell firstClosed)).anchor :=
    WordVertexPath.castWord (congrArg (fun word => word ++ [⟨cell, true⟩]) empty) path
  exact surface.incidence.dualEdge_nonloop cell true
    ((WordVertexPath.single_finish single).symm.trans (WordVertexPath.head_start single))

/-- The complementary original star arc ends at the shared cell's original second cached face. -/
theorem first_arc_last :
    arcLast surface _ firstClosed false (firstArc surface cell firstClosed) [⟨cell, false⟩]
      (firstRotation surface cell firstClosed) =
      (surface.incidence.corner (.interior cell true)).face := by
  have parts := arc_paths surface _ firstClosed false (firstArc surface cell firstClosed) [⟨cell, false⟩]
    (firstRotation surface cell firstClosed)
  exact (WordVertexPath.single_finish parts.2).trans (surface.incidence.dualEdge_finish cell false)

/-- The second complementary outer arc follows the same actual second-to-first original face endpoints. -/
theorem second_arc_path : WordVertexPath.Path surface.incidence.dualEdge (secondArc surface cell secondClosed)
    (surface.incidence.corner (.interior cell true)).face
    (surface.incidence.corner (.interior cell false)).face := by
  have path := rotatedStar_path surface _ secondClosed false (secondRotation surface cell secondClosed)
  exact (WordVertexPath.tail path).castStart (surface.incidence.dualEdge_finish cell false) |>.castFinish
    (second_anchor surface cell secondClosed)

/-- Contract the computed adjacent-star outer boundary across its actual proper first arc and second whole cell.

Both vertices retain their original closed-link parents. This certifies a
finite cellular contraction; additional embedding or intersection conditions
are needed to interpret an arbitrary input as an embedded disk.
-/
@[expose] def schedule : Contraction surface (boundary surface cell firstClosed secondClosed)
    (surface.incidence.corner (.interior cell false)).face := by
  let rotation := firstRotation surface cell firstClosed
  let anchor := (rotatedStar surface _ firstClosed false rotation).anchor
  let remaining := Contraction.cell (surface := surface) _ secondClosed false
    (secondRotation surface cell secondClosed)
  have remainingAt : Contraction surface (⟨cell, false⟩ :: secondArc surface cell secondClosed) anchor :=
    remaining.cast rfl ((second_anchor surface cell secondClosed).trans
      (first_anchor surface cell firstClosed).symm)
  have leave := (second_arc_path surface cell secondClosed).castStart
    (first_arc_last surface cell firstClosed).symm |>.castFinish
      (first_anchor surface cell firstClosed).symm
  let retained := Contraction.peel (surface := surface) _ firstClosed false
    (firstArc surface cell firstClosed) [⟨cell, false⟩]
    (firstArc_nonempty surface cell firstClosed)
    (by intro impossible; cases impossible) rotation [] (secondArc surface cell secondClosed)
    (.nil anchor) leave remainingAt
  exact retained.cast rfl (first_anchor surface cell firstClosed)

/-- The adjacent-star contraction crosses its two original positive vertex occurrences in sewing order. -/
theorem schedule_occurrences : (schedule surface cell firstClosed secondClosed).occurrences =
    [((surface.incidence.corner (.interior cell false)).vertex, false),
      ((surface.incidence.corner (.interior cell true)).vertex, false)] := by
  dsimp only [schedule]
  erw [Contraction.cast_occurrences]
  change _ :: (Contraction.cast _ _ _).occurrences = _
  erw [Contraction.cast_occurrences]
  rfl

end Purelib.Topology.Surface.Triangulation.Contraction.Adjacent
