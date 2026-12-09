module

public import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Data.Gaussian.Basic
import Mathlib.Data.Int.Cast.Defs
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

/-! # Signed face readings on an original triangulation -/

public section

namespace Purelib.Topology.Surface.Sewing.SewingRetraction

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon.Stokes

/-- Unit weights read the complete boundary occurrences of the same indexed faces. -/
private theorem whole_value {vertexCount faceCount : Nat}
    (faces : Fin faceCount → OrientedTriangle vertexCount) (value : OrientedEdge vertexCount → Canonical)
    (indices : List (Fin faceCount)) :
    faceValue faces value (whole indices) = wordValue value (indices.flatMap fun face => (faces face).boundary) := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      change ((1 : Int) : Canonical) * wordValue value (faces index).boundary +
        faceValue faces value (whole rest) =
        wordValue value ((faces index).boundary ++ rest.flatMap fun face => (faces face).boundary)
      rewrite [Int.cast_one, Gaussian.Basic.one_mul, wordValue_append]
      exact congrArg (wordValue value (faces index).boundary + ·) ih

/-- The actual internal pairs cancel under an antisymmetric reading. -/
private theorem paired_value {vertexCount : Nat} (value : OrientedEdge vertexCount → Canonical)
    (anti : ∀ edge, value edge.reverse = -value edge) (edges : List (OrientedEdge vertexCount)) :
    wordValue value (pairedEdgeOccurrences edges) = 0 := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
      change value edge + (value edge.reverse + wordValue value (pairedEdgeOccurrences rest)) = 0
      rewrite [anti edge, ih]
      ring1

/-- The original boundary reading is the complete unit-weighted signed face reading.

The constructor's incidence retains the actual ordered face bank and the
original opposite interior pairs of this mesh. The cancellation applies to
any antisymmetric reading on its original vertex labels.
-/
theorem boundary_value {vertexCount faceCount : Nat} (mesh : Triangulation vertexCount faceCount)
    (value : OrientedEdge vertexCount → Canonical) (anti : ∀ edge, value edge.reverse = -value edge) :
    wordValue value mesh.boundary =
      faceValue mesh.faces value (whole (List.ofFn (id : Fin faceCount → Fin faceCount))) := by
  let indices := List.ofFn (id : Fin faceCount → Fin faceCount)
  let read := OrientedTriangle.boundary (vertexCount := vertexCount)
  have originalFaces : indices.map mesh.faces = List.ofFn mesh.faces := OfFn.Basic.map_ofFn
  have occurrences : indices.flatMap (fun face => read (mesh.faces face)) = triangleEdgeOccurrences mesh.faces :=
    (Flatten.flatMap_map read mesh.faces indices).symm.trans
      (congrArg (fun entries => entries.flatMap read) originalFaces)
  symm
  calc
    faceValue mesh.faces value (whole indices) = wordValue value (triangleEdgeOccurrences mesh.faces) :=
      (whole_value mesh.faces value indices).trans (congrArg (wordValue value) occurrences)
    _ = wordValue value (mesh.boundary ++ pairedEdgeOccurrences mesh.internalEdges) :=
      wordValue_reordering value mesh.incidence
    _ = wordValue value mesh.boundary + wordValue value (pairedEdgeOccurrences mesh.internalEdges) :=
      wordValue_append value mesh.boundary _
    _ = wordValue value mesh.boundary :=
      (congrArg (wordValue value mesh.boundary + ·) (paired_value value anti mesh.internalEdges)).trans
        (Gaussian.Basic.add_zero _)

end Purelib.Topology.Surface.Sewing.SewingRetraction
