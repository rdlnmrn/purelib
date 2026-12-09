module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Reverse

/-! # Outer sides of original cyclic refinement rows -/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement

open Purelib.Data.Fin.Cyclic
open Purelib.Data.List
open Purelib.Topology.Polygon

variable {count : Nat} {positive : 0 < count} {interior : Nat} {index : Fin count}

/-- A row side with two outer endpoints is the native first side of a saved fan triangle.

The exact row readback classifies the original fan triangles and the
remaining second quadrilateral triangle. All other sides carry an
original inner vertex, and the resulting fan index retains its exact bound.
-/
public theorem row_outer_side (row : RefinedCyclicRow positive interior index)
    (face : Fin (interior + 2)) (side : Fin 3) :
    let triangle := row.patch.1 (Fin.cast row.faceCount.symm face)
    (∀ inner : Fin count, (triangle.edge side).start ≠ retainVertex interior (innerIndex inner)) →
    (∀ inner : Fin count, (triangle.edge side).finish ≠ retainVertex interior (innerIndex inner)) →
    ∃ fan : Fin (interior + 1), face = fan.castSucc ∧ side = 0 := by
  let triangle := row.patch.1 (Fin.cast row.faceCount.symm face)
  change (∀ inner : Fin count, (triangle.edge side).start ≠ retainVertex interior (innerIndex inner)) →
    (∀ inner : Fin count, (triangle.edge side).finish ≠ retainVertex interior (innerIndex inner)) →
    ∃ fan : Fin (interior + 1), face = fan.castSucc ∧ side = 0
  have read := row_face_read row face
  by_cases front : face.val < interior + 1
  · have third : triangle.third = retainVertex interior (innerIndex index) := by
      rewrite [dite_eq_left front] at read
      exact congrArg Stokes.OrientedTriangle.third read
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) side
    · intro _ _
      exact ⟨⟨face.val, front⟩, Fin.ext rfl, rfl⟩
    · intro _ noFinish
      exact (noFinish index third).elim
    · intro noStart _
      exact (noStart index third).elim
  · let next := Successor.cyclicSuccessor positive index
    rewrite [dite_eq_right front] at read
    have second : triangle.second = retainVertex interior (innerIndex index) :=
      congrArg Stokes.OrientedTriangle.second read
    have third : triangle.third = retainVertex interior (innerIndex next) :=
      congrArg Stokes.OrientedTriangle.third read
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) side
    · intro _ noFinish
      exact (noFinish index second).elim
    · intro noStart _
      exact (noStart index second).elim
    · intro noStart _
      exact (noStart next third).elim

/-- The original first side of a saved fan occurs in the complete refined outer word. -/
public theorem row_fan_edge_mem (rows : CyclicOuterRefinement positive interior)
    (index : Fin count) (fan : Fin (interior + 1)) :
    let row := rows.row index
    ((row.patch.1 (Fin.cast row.faceCount.symm fan.castSucc)).edge 0) ∈
      refinedOuterBoundary positive interior := by
  let row := rows.row index
  let original := refinedQuadrilateral positive interior index
  have length : row.middle.length = interior :=
    (congrArg List.length row.middle_eq).trans (outerMiddleWord_length interior index)
  let native := Fin.cast (congrArg Nat.succ length).symm fan
  have indexRead : Fin.cast row.faceCount.symm fan.castSucc = native.castSucc := Fin.ext rfl
  have read := (congrArg row.patch.1 indexRead).trans (row.patch.2.property.1 native)
  let values := fun index : Fin (row.middle.length + 1) =>
    (IndexedQuadrilateral.outerFaces original.first original.second original.third row.middle index).edge 0
  have inRow : values native ∈ List.ofFn values := OfFn.Basic.mem_ofFn.mpr ⟨native, rfl⟩
  let chain (index : Fin count) :=
    IndexedQuadrilateral.outerChain (refinedQuadrilateral positive interior index).first
      (refinedQuadrilateral positive interior index).second (outerMiddleWord interior index)
  have word : List.ofFn values = chain index :=
    (IndexedQuadrilateral.outerFaces_outer_word original.first original.second original.third row.middle).trans
      (congrArg (IndexedQuadrilateral.outerChain original.first original.second) row.middle_eq)
  have known : values native ∈ chain index := Eq.mp (congrArg (fun edges => values native ∈ edges) word) inRow
  have position : index ∈ (List.ofFn fun current : Fin count => current).reverse :=
    (Reverse.mem_reverse _).mpr (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
  have member : values native ∈ refinedOuterBoundary positive interior :=
    Flatten.mem_flatMap.mpr ⟨index, position, known⟩
  exact Eq.mpr (congrArg (fun edge => edge ∈ refinedOuterBoundary positive interior)
    (congrArg (fun triangle => triangle.edge 0) read)) member

end Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement
