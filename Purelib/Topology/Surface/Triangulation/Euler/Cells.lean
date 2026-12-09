module

import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Tactic.QuotientFreeOmega

/-! # Accounting for the original edge and face occurrences -/

public section

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Data.List

variable {vertexCount faceCount : Nat}

/-- The retained paired internal cells account for two actual occurrences each. -/
private theorem paired_length {count : Nat} (internal : List (OrientedEdge count)) :
    (pairedEdgeOccurrences internal).length = 2 * internal.length := by
  induction internal with
  | nil => rfl
  | cons head tail ih =>
    rw [pairedEdgeOccurrences, List.length_cons, List.length_cons, List.length_cons, ih]
    omega0

/-- The original incidence counts three corners per actual face and one or two occurrences per edge cell. -/
theorem cell_count (surface : Triangulation vertexCount faceCount) :
    3 * faceCount = surface.boundary.length + 2 * surface.internalEdges.length := by
  have count := Permutation.length_eq surface.incidence.toPerm
  unfold triangleEdgeOccurrences at count
  rw [Flatten.flatMap_length_of_constant _ _ 3 (fun _ _ => rfl), OfFn.Basic.length_ofFn,
    Append.length_append, paired_length] at count
  exact (Nat.mul_comm _ _).trans count

/-- Twice Euler equals twice vertices minus the original boundary and face counts.

Each checked face contributes three directed edges. Internal edges pair two
occurrences, while each boundary edge contributes one occurrence.
-/
theorem twice_eulerCharacteristic (surface : Triangulation vertexCount faceCount) :
    2 * surface.eulerCharacteristic =
      2 * (vertexCount : Int) - (surface.boundary.length : Int) - (faceCount : Int) := by
  have count := surface.cell_count
  unfold eulerCharacteristic
  omega0

end Purelib.Topology.Polygon.Stokes.Triangulation
