module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.Rows.Boundary.Corners
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Tactic.QuotientFreeOmega

/-! # Bounded original transitions along horizontal row boundaries -/

public section

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows.Triangulation

open Purelib.Data
open Purelib.Data.List

universe u v w

variable {Row : Type u} {Payload : Type v} {Query : Type w} {count : Nat}
  {length : Row → Fin count → Nat}
  {read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload}
  {minimum : ∀ values row, 2 ≤ length values row} {first : Fin count}
  (retained : Triangulation length read minimum first)

/-- Zipping two original bounded tables materializes their pointwise pairs in that same order. -/
private theorem zip_ofFn {A B : Type _} {size : Nat} (left : Fin size → A) (right : Fin size → B) :
    (List.ofFn left).zip (List.ofFn right) = List.ofFn (fun index => (left index, right index)) := by
  induction size with
  | zero => rfl
  | succ size ih =>
      rewrite [OfFn.Basic.ofFn_succ (function := left), OfFn.Basic.ofFn_succ (function := right),
        OfFn.Basic.ofFn_succ (function := fun index => (left index, right index))]
      exact congrArg (List.cons (left 0, right 0)) (ih (fun index => left index.succ) (fun index => right index.succ))

/-- The paired saved side words read the same bounded transitions in order. -/
theorem boundary_neighbors_ofFn (two : 2 ≤ count) :
    let side := sideAt retained.sizes retained.sides first
    retained.boundary_neighbors =
      List.ofFn (fun step : Fin (count - 1) => (side step.val, side (step.val + 1))) := by
  let side := sideAt retained.sizes retained.sides first
  have aligned {Item : Type _} (lookup : Nat → Item) (count : Nat) (two : 2 ≤ count) :
      let middle := List.ofFn (fun index : Fin (count - 2) => lookup (index.val + 1))
      (lookup 0 :: middle).zip (middle ++ [lookup (count - 1)]) =
        List.ofFn (fun step : Fin (count - 1) => (lookup step.val, lookup (step.val + 1))) := by
    cases count with
    | zero => exact (Nat.not_succ_le_zero _ two).elim
    | succ count =>
        cases count with
        | zero => exact (show False from by omega0).elim
        | succ size =>
            have starts := OfFn.Basic.ofFn_succ (function := fun index : Fin (size + 1) => lookup index.val)
            have ends := OfFn.Basic.ofFn_succ_last
              (function := fun index : Fin (size + 1) => lookup (index.val + 1))
            exact (congrArg₂ List.zip starts.symm ends.symm).trans (zip_ofFn _ _)
  exact aligned side count two

/-- The bottom boundary reads the original row transitions at their first stored vertices. -/
theorem boundary_bottom_ofFn (query : Payload → Query) (last : Fin count) (two : 2 ≤ count) :
    let side := sideAt retained.sizes retained.sides first
    let start := fun index => query (retained.vertices (side index).1)
    (retained.boundary_words query last).1 =
      List.ofFn (fun step : Fin (count - 1) => (start step.val, start (step.val + 1))) := by
  let atStart := fun side : SideWord (Fin.Family.total count (sizeAt retained.sizes)) =>
    query (retained.vertices side.1)
  exact (congrArg (List.map (fun pair => (atStart pair.1, atStart pair.2)))
    (retained.boundary_neighbors_ofFn two)).trans OfFn.Basic.map_ofFn

/-- Reorienting the saved top word reads the same bounded transitions at their last stored vertices. -/
theorem boundary_top_ofFn (query : Payload → Query) (last : Fin count) (two : 2 ≤ count) :
    let side := sideAt retained.sizes retained.sides first
    let finish := fun index => query (retained.vertices (side index).2.1)
    (retained.boundary_words query last).2.2.1.reverse.map Prod.swap =
      List.ofFn (fun step : Fin (count - 1) => (finish step.val, finish (step.val + 1))) := by
  let atEnd := fun side : SideWord (Fin.Family.total count (sizeAt retained.sizes)) =>
    query (retained.vertices side.2.1)
  let reading := fun pair : SideWord _ × SideWord _ => (atEnd pair.2, atEnd pair.1)
  change (retained.boundary_neighbors.reverse.map reading).reverse.map Prod.swap = _
  rewrite [← Reverse.map_reverse reading, Reverse.reverse_reverse, Map.map_map]
  exact (congrArg (List.map (Prod.swap ∘ reading)) (retained.boundary_neighbors_ofFn two)).trans
    OfFn.Basic.map_ofFn

/-- The two actual horizontal corner words have one occurrence per original row transition. -/
theorem boundary_horizontal_lengths (query : Payload → Query) (last : Fin count)
    (boundary : retained.Boundary query last) (two : 2 ≤ count) :
    boundary.2.val.1.length = count - 1 ∧ boundary.2.val.2.2.1.length = count - 1 := by
  let read := retained.boundary_read query
  let bottom := boundary.2.val.1
  let top := boundary.2.val.2.2.1
  have bottomRead : bottom.map read = (retained.boundary_words query last).1 :=
    congrArg Prod.fst boundary.2.property.2
  have topRead : top.map read = (retained.boundary_words query last).2.2.1 :=
    congrArg (fun words => words.2.2.1) boundary.2.property.2
  have bottomWord := bottomRead.trans (retained.boundary_bottom_ofFn query last two)
  have topWord := (congrArg (fun word : List (Query × Query) => word.reverse.map Prod.swap) topRead).trans
    (retained.boundary_top_ofFn query last two)
  exact ⟨(Map.length_map read bottom).symm.trans
    ((congrArg List.length bottomWord).trans OfFn.Basic.length_ofFn),
    (Map.length_map read top).symm.trans ((Reverse.length_reverse (top.map read)).symm.trans
      ((Map.length_map Prod.swap (top.map read).reverse).symm.trans
        ((congrArg List.length topWord).trans OfFn.Basic.length_ofFn)))⟩

/-- Read the complete original payload at the start of the same bounded saved side. -/
theorem boundary_start_vertex (row : Fin count) :
    retained.vertices (sideAt retained.sizes retained.sides first row.val).1 =
      read retained.rowValues row ⟨0, by have bound := minimum retained.rowValues row; omega0⟩ :=
  (congrArg (fun side => retained.vertices side.1) (retained.side_row row)).trans
    ((congrArg retained.vertices (side_first retained.sizes (minimum retained.rowValues) row)).trans
      (retained.vertex_label row _))

/-- Read the complete original payload at the end of the same bounded saved side. -/
theorem boundary_end_vertex (row : Fin count) :
    retained.vertices (sideAt retained.sizes retained.sides first row.val).2.1 =
      read retained.rowValues row ⟨length retained.rowValues row - 1,
        by have bound := minimum retained.rowValues row; omega0⟩ :=
  (congrArg (fun side => retained.vertices side.2.1) (retained.side_row row)).trans
    ((congrArg retained.vertices (side_last retained.sizes (minimum retained.rowValues) row)).trans
      (retained.vertex_label row _))

end Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows.Triangulation
