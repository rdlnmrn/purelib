module

public import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Uniqueness of retained directed triangle-side occurrences -/

namespace Purelib.Topology.Polygon.Stokes

open Purelib.Data.List

/-- A duplicate-free edge spine identifies both indices of a repeated directed side.

Each directed side is read at its original position in the retained
ordered triangle bank. Its position is the face index times three plus
the side index.
-/
public theorem edge_indices_eq_of_nodup {vertexCount faceCount : Nat}
    (faces : Fin faceCount → OrientedTriangle vertexCount)
    (unique : (triangleEdgeOccurrences faces).Nodup)
    (first last : Fin faceCount) (firstSide lastSide : Fin 3)
    (same : (faces first).edge firstSide = (faces last).edge lastSide) :
    first = last ∧ firstSide = lastSide := by
  let rows := List.ofFn faces
  let width (triangle : OrientedTriangle vertexCount) (_ : triangle ∈ rows) :
      triangle.boundary.length = 3 := rfl
  let row (face : Fin faceCount) : Fin rows.length :=
    Fin.cast (OfFn.Basic.length_ofFn (function := faces)).symm face
  let bound (face : Fin faceCount) (side : Fin 3) :
      face.val * 3 + side.val < (triangleEdgeOccurrences faces).length :=
    Flatten.flatMap_index_lt rows OrientedTriangle.boundary 3 width (row face) side
  have read (face : Fin faceCount) (side : Fin 3) :
      (triangleEdgeOccurrences faces)[face.val * 3 + side.val]'(bound face side) =
        (faces face).edge side := by
    have readRow := OfFn.Basic.getElem_ofFn faces face (row face).isLt
    have readEdge := Flatten.getElem_flatMap_uniform rows OrientedTriangle.boundary 3 width
      face.val (row face).isLt side.val side.isLt (bound face side)
    have readSide (triangle : OrientedTriangle vertexCount) :
        triangle.boundary[side.val]'(show side.val < triangle.boundary.length from side.isLt) =
          triangle.edge side :=
      OfFn.Basic.getElem_ofFn triangle.edge side side.isLt
    exact readEdge.trans ((readSide _).trans (congrArg (fun triangle => triangle.edge side) readRow))
  have position := Nodup.getElem_index_injective unique (bound first firstSide) (bound last lastSide)
    ((read first firstSide).trans (same.trans (read last lastSide).symm))
  have firstBound := firstSide.isLt
  have lastBound := lastSide.isLt
  exact ⟨Fin.ext (by omega0), Fin.ext (by omega0)⟩

end Purelib.Topology.Polygon.Stokes
