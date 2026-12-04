module

public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Gluing
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Surface.Triangulation.Euler.Cells
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega

/-! # Euler characteristic of occurrence refinement -/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

open Purelib.Topology.Polygon
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- The actual six-child occurrence refinement preserves the original Euler characteristic.

The count uses the original edge-cell positions, including boundary cells and
distinct cells with equal endpoints. The refined banks contribute two halves
per original cell and one spoke cell per child, while vertices retain the
original vertices, one midpoint per original cell and one center per face.
-/
theorem euler_preserved (checked : OccurrenceIncidence gluing) :
    (triangulation checked).eulerCharacteristic = owner.eulerCharacteristic := by
  unfold Stokes.Triangulation.eulerCharacteristic
  change (vertexCount' owner : Int) -
    (((boundaryEdges checked).length + (internalEdges checked).length : Nat) : Int) +
    (childCount owner : Int) = _
  rewrite [boundaryEdges_length, internalEdges_length]
  unfold vertexCount' edgeCount refinedBoundaryCount refinedInternalCount
  omega0

/-- The same original boundary edge-cell positions each produce their two directed midpoint halves.

Each boundary ordinal supplies its own midpoint. Parallel edge occurrences
remain indexed separately even when their original endpoint labels agree.
-/
@[expose] def midpointBoundary {targetCount : Nat} (parent : Stokes.Triangulation vertexCount faceCount)
    (vertices : Fin vertexCount → Fin targetCount) (midpoint : Fin parent.boundary.length → Fin targetCount) :
    List (Stokes.OrientedEdge targetCount) :=
  (List.ofFn fun index : Fin parent.boundary.length => index).flatMap fun index =>
    let edge := parent.boundary[index.val]'index.isLt
    [⟨vertices edge.start, midpoint index⟩, ⟨midpoint index, vertices edge.finish⟩]

/-- The midpoint word has two outgoing occurrences for each exact original boundary cell. -/
theorem midpointBoundary_length {targetCount : Nat} (parent : Stokes.Triangulation vertexCount faceCount)
    (vertices : Fin vertexCount → Fin targetCount) (midpoint : Fin parent.boundary.length → Fin targetCount) :
    (midpointBoundary parent vertices midpoint).length = 2 * parent.boundary.length := by
  unfold midpointBoundary
  rw [Flatten.flatMap_length_of_constant _ _ 2 (fun _ _ => rfl), OfFn.Basic.length_ofFn]
  exact Nat.mul_comm _ _

/-- A four-child midpoint refinement preserves its parent’s exact original Euler characteristic.

The actual vertex bank retains one new position per original edge cell.
The refined face count is four times the original count, and the refined
boundary realizes the two directed halves of each actual original boundary cell. Both retained
incidence proofs derive the unprescribed internal-cell count.
-/
theorem euler_preserved_of_midpoints {targetVertices targetFaces : Nat}
    (parent : Stokes.Triangulation vertexCount faceCount)
    (refined : Stokes.Triangulation targetVertices targetFaces)
    (vertices : Fin vertexCount → Fin targetVertices) (midpoint : Fin parent.boundary.length → Fin targetVertices)
    (vertexCount_eq : targetVertices = vertexCount + edgeCount parent)
    (faceCount_eq : targetFaces = 4 * faceCount)
    (boundary : List.Perm refined.boundary (midpointBoundary parent vertices midpoint)) :
    refined.eulerCharacteristic = parent.eulerCharacteristic := by
  have parentCount := parent.cell_count
  have refinedCount := refined.cell_count
  have boundaryCount := (Permutation.length_eq boundary).trans (midpointBoundary_length parent vertices midpoint)
  unfold edgeCount at vertexCount_eq
  unfold Stokes.Triangulation.eulerCharacteristic
  omega0

end Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
