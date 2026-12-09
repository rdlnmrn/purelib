module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.Rows.Boundary.Corners
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse

/-! # Directed readings of the original radial side words -/

public section

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows.Triangulation

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Surface.Triangulation

universe u v w

variable {Row : Type u} {Payload : Type v} {Query : Type w} {count : Nat}
  {length : Row → Fin count → Nat}
  {read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload}
  {minimum : ∀ values row, 2 ≤ length values row} {first : Fin count}
  (retained : Triangulation length read minimum first)

/-- Project both actual neighboring readings while preserving the original adjacent-pair word. -/
private theorem project_zip {Alpha : Type u} {Beta : Type v} (project : Alpha → Beta)
    (entries : List Alpha) :
    (entries.zip entries.tail).map (fun pair => (project pair.1, project pair.2)) =
      (entries.map project).zip (entries.map project).tail := by
  induction entries with
  | nil => rfl
  | cons first rest ih =>
      cases rest with
      | nil => rfl
      | cons next tail => exact congrArg (List.cons (project first, project next)) ih

/-- Undo the original order reversal and the original endpoint swap together. -/
private theorem reverse_swapped {Alpha : Type u} (pairs : List (Alpha × Alpha)) :
    ((pairs.reverse.map Prod.swap).reverse.map Prod.swap) = pairs := by
  have read : (pairs.reverse.reverse.map (Prod.swap ∘ Prod.swap)) = pairs.reverse.reverse := by
    generalize pairs.reverse.reverse = entries
    induction entries with
    | nil => rfl
    | cons pair rest ih =>
        cases pair with
        | mk first last => exact congrArg (List.cons (first, last)) ih
  exact (congrArg (List.map Prod.swap) (Reverse.map_reverse Prod.swap pairs.reverse).symm).trans
    ((Map.map_map Prod.swap Prod.swap pairs.reverse.reverse).trans
      (read.trans (Reverse.reverse_reverse pairs)))

/-- Project the actual ordered row values at their same original bounded radial indices. -/
@[expose] def sideReadings (project : Payload → Query) (row : Fin count) : List Query :=
  List.ofFn (fun position : Fin (length retained.rowValues row) => project (read retained.rowValues row position))

/-- Project a whole adjacent-pair word through its original row readings. -/
private theorem side_projection (project : Payload → Query) (row : Fin count) :
    let original := retained.sideReadings id row
    let projected := retained.sideReadings project row
    (original.zip original.tail).map (fun pair => (project pair.1, project pair.2)) =
      projected.zip projected.tail :=
  let original := retained.sideReadings id row
  let projected := retained.sideReadings project row
  have values : original.map project = projected := OfFn.Basic.map_ofFn
  (project_zip project original).trans (congrArg (fun entries => entries.zip entries.tail) values)

/-- The actual following-side corners read successive original row queries in forward order. -/
theorem following_side (last : Fin count) (boundary : retained.Boundary (id : Payload → Payload) last)
    (project : Payload → Query) :
    let readings := retained.sideReadings project last
    boundary.2.val.2.1.map (retained.boundary_read project) = readings.zip readings.tail :=
  let side (words : List (Payload × Payload) × List (Payload × Payload) ×
      List (Payload × Payload) × List (Payload × Payload)) := words.2.1
  let mapPair (pair : Payload × Payload) := (project pair.1, project pair.2)
  Map.map_comp_eq (retained.boundary_read id) mapPair
    (congrArg side boundary.2.property.2) (retained.side_projection project last)

/-- The reversed native current corners read successive original row queries in forward order.

The reversed occurrence order and the swapped endpoints preserve both
bounded corner indices of each original source.
-/
theorem current_side (last : Fin count) (boundary : retained.Boundary (id : Payload → Payload) last)
    (project : Payload → Query) :
    let readings := retained.sideReadings project first
    boundary.2.val.2.2.2.reverse.map (Prod.swap ∘ retained.boundary_read project) =
      readings.zip readings.tail := by
  let corners := boundary.2.val.2.2.2
  let original := retained.sideReadings id first
  let readPair := retained.boundary_read (id : Payload → Payload)
  let mapPair (pair : Payload × Payload) := (project pair.1, project pair.2)
  let side (words : List (Payload × Payload) × List (Payload × Payload) ×
      List (Payload × Payload) × List (Payload × Payload)) := words.2.2.2
  have raw : corners.map readPair = (original.zip original.tail).reverse.map Prod.swap :=
    congrArg side boundary.2.property.2
  have forward : corners.reverse.map (Prod.swap ∘ readPair) = original.zip original.tail :=
    Map.map_comp_eq readPair Prod.swap (Reverse.map_reverse readPair corners)
      ((congrArg (fun pairs => pairs.reverse.map Prod.swap) raw).trans
        (reverse_swapped (original.zip original.tail)))
  exact Map.map_comp_eq (Prod.swap ∘ readPair) mapPair forward (retained.side_projection project first)

end Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows.Triangulation
