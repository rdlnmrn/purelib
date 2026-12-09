module

public import Purelib.Topology.Surface.Triangulation.Insertion
import Purelib.Data.List.Map
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Vertex labels for a family of independent insertions -/

namespace Purelib.Topology.Surface.Triangulation.Insertion

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

/-- Place a single appended vertex at its own position after the common old label bank.

Every old label uses the same prefix inclusion for the whole family.
The supplied family index determines only the new vertex.
-/
@[expose] public def placeInFamily {vertexCount familyCount : Nat} (family : Fin familyCount)
    (vertex : Fin (vertexCount + 1)) : Fin (vertexCount + familyCount) :=
  if old : vertex.val < vertexCount then Fin.castAdd familyCount ⟨vertex.val, old⟩
  else Fin.natAdd vertexCount family

/-- An old label keeps its original index in the common prefix. -/
public theorem placeInFamily_old {vertexCount familyCount : Nat}
    (family : Fin familyCount) (vertex : Fin vertexCount) :
    placeInFamily family (oldVertex vertex) = Fin.castAdd familyCount vertex :=
  dite_eq_left vertex.isLt

/-- The inserted label is placed at the given original family index. -/
public theorem placeInFamily_new {vertexCount familyCount : Nat} (family : Fin familyCount) :
    placeInFamily family (newVertex vertexCount) = Fin.natAdd vertexCount family :=
  dite_eq_right (Nat.lt_irrefl vertexCount)

/-- Distinct family entries occupy distinct appended labels. -/
public theorem familyVertex_injective (vertexCount : Nat) {familyCount : Nat} :
    Function.Injective (Fin.natAdd vertexCount : Fin familyCount → Fin (vertexCount + familyCount)) :=
  fun _ _ same => Fin.ext (Nat.add_left_cancel (congrArg Fin.val same))

/-- An appended family label is disjoint from every old label. -/
public theorem familyVertex_ne_old {vertexCount familyCount : Nat}
    (family : Fin familyCount) (vertex : Fin vertexCount) :
    Fin.natAdd vertexCount family ≠ Fin.castAdd familyCount vertex := by
  intro same
  have index : vertexCount + family.val = vertex.val := congrArg Fin.val same
  exact Nat.not_lt.mpr ((Nat.le_add_right vertexCount family.val).trans_eq index) vertex.isLt

/-- Every single insertion embeds its complete vertex bank into the common family bank. -/
public theorem placeInFamily_injective {vertexCount familyCount : Nat} (family : Fin familyCount) :
    Function.Injective (placeInFamily (vertexCount := vertexCount) family) := by
  intro first second same
  have last (index : Fin (vertexCount + 1)) (notOld : ¬index.val < vertexCount) :
      index = newVertex vertexCount :=
    Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ index.isLt) (Nat.le_of_not_lt notOld))
  have onOld (index : Fin (vertexCount + 1)) (old : index.val < vertexCount) :
      placeInFamily family index = Fin.castAdd familyCount (⟨index.val, old⟩ : Fin vertexCount) :=
    dite_eq_left old
  have onNew (index : Fin (vertexCount + 1)) (notOld : ¬index.val < vertexCount) :
      placeInFamily family index = Fin.natAdd vertexCount family :=
    (congrArg (placeInFamily family) (last index notOld)).trans (placeInFamily_new family)
  by_cases firstOld : first.val < vertexCount
  · by_cases secondOld : second.val < vertexCount
    · have equal := (onOld first firstOld).symm.trans (same.trans (onOld second secondOld))
      exact Fin.ext (congrArg (fun index : Fin (vertexCount + familyCount) => index.val) equal)
    · exact False.elim (familyVertex_ne_old family _
        ((onNew second secondOld).symm.trans (same.symm.trans (onOld first firstOld))))
  · by_cases secondOld : second.val < vertexCount
    · exact False.elim (familyVertex_ne_old family _
        ((onNew first firstOld).symm.trans (same.trans (onOld second secondOld))))
    · exact (last first firstOld).trans (last second secondOld).symm

/-- A retained ordered old triangle reads through the same common prefix. -/
public theorem placeInFamily_triangle {vertexCount familyCount : Nat} (family : Fin familyCount)
    (triangle : OrientedTriangle vertexCount) :
    VertexSewing.OrientedTriangle.map (placeInFamily family)
        (VertexSewing.OrientedTriangle.map oldVertex triangle) =
      VertexSewing.OrientedTriangle.map (Fin.castAdd familyCount) triangle := by
  unfold VertexSewing.OrientedTriangle.map
  rw [placeInFamily_old, placeInFamily_old, placeInFamily_old]

/-- Relabel an old ordered boundary by the common family inclusion.

The first map injects the old labels into a single insertion. The second
map places that insertion in the family. Their composite on the old word
keeps every original edge occurrence and orientation in order.
-/
public theorem placeInFamily_boundary {vertexCount familyCount : Nat} (family : Fin familyCount)
    (word : List (OrientedEdge vertexCount)) :
    (word.map (VertexSewing.OrientedEdge.map oldVertex)).map
        (VertexSewing.OrientedEdge.map (placeInFamily family)) =
      word.map (VertexSewing.OrientedEdge.map (Fin.castAdd familyCount)) := by
  let localMap := VertexSewing.OrientedEdge.map (oldVertex (vertexCount := vertexCount))
  let familyMap := VertexSewing.OrientedEdge.map (placeInFamily (vertexCount := vertexCount) family)
  exact (Map.map_map familyMap localMap word).trans
    (Map.map_congr_left (fun edge _ => congrArg₂ OrientedEdge.mk
      (placeInFamily_old family edge.start) (placeInFamily_old family edge.finish)))

end Purelib.Topology.Surface.Triangulation.Insertion
