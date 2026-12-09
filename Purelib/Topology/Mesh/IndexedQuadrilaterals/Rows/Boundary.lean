module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.Rows
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.Reverse
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Ordered full-payload boundaries of the saved row mesh

The original open-row boundary retains every bottom join, the last radial
side, the reversed top joins and the reversed first radial side. Mapping
the complete saved payloads preserves these four ordered parts, including
separate owners whose numerical observations happen to coincide.
-/

public section

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Cut.JumpPaths

universe u v w

namespace SideWord

/-- Reading an original side's directed edges retains consecutive complete payload pairs in their original order. -/
theorem query_pairs {count : Nat} {Query : Type w} (read : Fin count → Query) (side : SideWord count) :
    side.edges.map (fun edge => (read edge.start, read edge.finish)) =
      (side.vertices.map read).zip (side.vertices.map read).tail := by
  rcases side with ⟨first, last, middle⟩
  induction middle generalizing first with
  | nil => rfl
  | cons next remaining ih =>
      change (read first, read next) ::
        (outerChain next last remaining).map (fun edge => (read edge.start, read edge.finish)) =
          (read first, read next) ::
            ((next :: (remaining ++ [last])).map read).zip ((remaining ++ [last]).map read)
      exact congrArg (List.cons (read first, read next)) (ih next)

end SideWord

/-- Full payload readings retain reversed order and swap each same original pair. -/
private theorem reverse_pairs {count : Nat} {Query : Type w} (read : Fin count → Query)
    (edges : List (Stokes.OrientedEdge count)) :
    (CutPath.reverse edges).map (fun edge => (read edge.start, read edge.finish)) =
      (edges.map (fun edge => (read edge.start, read edge.finish))).reverse.map Prod.swap := by
  rewrite [CutPath.reverse, Map.map_map,
    ← Reverse.map_reverse (fun edge : Stokes.OrientedEdge count => (read edge.start, read edge.finish)) edges,
    Map.map_map]
  exact Map.map_congr_left (fun _ _ => rfl)

/-- The original open-row recursion preserves bottom joins, its last side and the reversed top joins literally. -/
private theorem openRows_pairs {count : Nat} {Query : Type w} (read : Fin count → Query)
    (first : SideWord count) (middle : List (SideWord count)) (last : SideWord count) :
    (openRows first (middle ++ [last])).map (fun edge => (read edge.start, read edge.finish)) =
      (((first :: middle).zip (middle ++ [last])).map (fun pair => (read pair.1.1, read pair.2.1)) ++
        last.edges.map (fun edge => (read edge.start, read edge.finish))) ++
          ((first :: middle).zip (middle ++ [last])).reverse.map
            (fun pair => (read pair.2.2.1, read pair.1.2.1)) := by
  induction middle generalizing first with
  | nil =>
      change ([(⟨first.1, last.1⟩ : Stokes.OrientedEdge count)] ++ last.edges ++
        [(⟨last.2.1, first.2.1⟩ : Stokes.OrientedEdge count)]).map
          (fun edge : Stokes.OrientedEdge count => (read edge.start, read edge.finish)) = _
      rewrite [Map.map_append, Map.map_append]
      rfl
  | cons next remaining ih =>
      change ([(⟨first.1, next.1⟩ : Stokes.OrientedEdge count)] ++ openRows next (remaining ++ [last]) ++
        [(⟨next.2.1, first.2.1⟩ : Stokes.OrientedEdge count)]).map
          (fun edge : Stokes.OrientedEdge count => (read edge.start, read edge.finish)) = _
      rewrite [Map.map_append, Map.map_append, ih next]
      let pairs : List (SideWord count × SideWord count) :=
        (next :: remaining).zip (remaining ++ [last])
      change
        ([(read first.1, read next.1)] ++
          ((pairs.map (fun pair => (read pair.1.1, read pair.2.1)) ++
            last.edges.map (fun edge => (read edge.start, read edge.finish))) ++
              pairs.reverse.map (fun pair => (read pair.2.2.1, read pair.1.2.1)))) ++
                [(read next.2.1, read first.2.1)] =
        ((((first, next) :: pairs).map (fun pair => (read pair.1.1, read pair.2.1)) ++
          last.edges.map (fun edge => (read edge.start, read edge.finish))) ++
            ((first, next) :: pairs).reverse.map (fun pair => (read pair.2.2.1, read pair.1.2.1)))
      rewrite [Reverse.reverse_cons, Map.map_append]
      simp only [List.map_cons, List.map_nil, Append.append_assoc]
      rfl

/-- The bounded successor row table splits into its original interior rows and its same last row. -/
private theorem following_rows_last {Alpha : Type u} (count : Nat) (two : 2 ≤ count) (rows : Nat → Alpha) :
    List.ofFn (fun index : Fin (count - 1) => rows (index.val + 1)) =
      List.ofFn (fun index : Fin (count - 2) => rows (index.val + 1)) ++ [rows (count - 1)] := by
  cases count with
  | zero => exact (Nat.not_succ_le_zero _ two).elim
  | succ count =>
      cases count with
      | zero =>
          have impossible : False := by omega0
          exact impossible.elim
      | succ count => exact OfFn.Basic.ofFn_succ_last

namespace Rows.Triangulation

variable {Row : Type u} {Payload : Type v} {count : Nat}
  {length : Row → Fin count → Nat}
  {read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload}
  {minimum : ∀ values row, 2 ≤ length values row} {first : Fin count}
  (retained : Triangulation length read minimum first)

/-- The saved mesh keeps the exact original ordered outer row boundary. -/
theorem boundary_eq :
    retained.mesh.boundary = openRows (sideAt retained.sizes retained.sides first 0)
      (List.ofFn (fun index : Fin (count - 1) => sideAt retained.sizes retained.sides first (index.val + 1))) ++
        CutPath.reverse (sideAt retained.sizes retained.sides first 0).edges :=
  retained.mesh_boundary

/-- Each saved side reads the complete original query word, including its distinct endpoint owners. -/
theorem row_query_pairs {Query : Type w} (query : Payload → Query) (row : Fin count) :
    (sideAt retained.sizes retained.sides first row.val).edges.map
        (fun edge => (query (retained.vertices edge.start), query (retained.vertices edge.finish))) =
      (List.ofFn (fun position : Fin (length retained.rowValues row) =>
        query (read retained.rowValues row position))).zip
          (List.ofFn (fun position : Fin (length retained.rowValues row) =>
            query (read retained.rowValues row position))).tail := by
  let reading := fun label => query (retained.vertices label)
  have verticesRead : (side retained.sizes (minimum retained.rowValues) row).vertices.map reading =
      List.ofFn (fun position : Fin (length retained.rowValues row) => query (read retained.rowValues row position)) :=
    (congrArg (List.map reading) (side_vertices retained.sizes (minimum retained.rowValues) row)).trans
      ((OfFn.Basic.map_ofFn).trans
        (OfFn.Basic.ofFn_congr (fun position => congrArg query (retained.vertex_label row position))))
  exact (congrArg
      (fun actual : SideWord (Fin.Family.total count (sizeAt retained.sizes)) => actual.edges.map
        (fun edge : Stokes.OrientedEdge (Fin.Family.total count (sizeAt retained.sizes)) =>
          (reading edge.start, reading edge.finish))) (retained.side_row row)).trans
    ((SideWord.query_pairs reading _).trans
      (congrArg (fun values : List Query => values.zip values.tail) verticesRead))

/-- The complete saved query boundary has four exact ordered parts without identifying any endpoint owners.

Bottom joins remain forward occurrences. The last radial row is followed
by reversed top joins and the reversed first radial row. Every query is
read from the same retained global payload vector.
-/
theorem boundary_query_pairs {Query : Type w} (query : Payload → Query) (two : 2 ≤ count) :
    let rows := sideAt retained.sizes retained.sides first
    let middle := List.ofFn (fun index : Fin (count - 2) => rows (index.val + 1))
    let pairs := (rows 0 :: middle).zip (middle ++ [rows (count - 1)])
    let reading := fun label => query (retained.vertices label)
    retained.mesh.boundary.map (fun edge => (reading edge.start, reading edge.finish)) =
      ((pairs.map (fun pair => (reading pair.1.1, reading pair.2.1)) ++
        (rows (count - 1)).edges.map (fun edge => (reading edge.start, reading edge.finish))) ++
          pairs.reverse.map (fun pair => (reading pair.2.2.1, reading pair.1.2.1))) ++
            ((rows 0).edges.map (fun edge => (reading edge.start, reading edge.finish))).reverse.map Prod.swap := by
  let rows := sideAt retained.sizes retained.sides first
  let reading := fun label => query (retained.vertices label)
  have split := following_rows_last count two rows
  have original := congrArg
    (List.map (fun edge : Stokes.OrientedEdge _ => (reading edge.start, reading edge.finish))) retained.boundary_eq
  exact original.trans ((congrArg (fun following =>
      (openRows (rows 0) following ++ CutPath.reverse (rows 0).edges).map
        (fun edge => (reading edge.start, reading edge.finish))) split).trans
    ((Map.map_append _ _ _).trans
      (congrArg₂ List.append (openRows_pairs reading (rows 0) _ (rows (count - 1)))
        (reverse_pairs reading (rows 0).edges))))

end Rows.Triangulation

end Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral

end
