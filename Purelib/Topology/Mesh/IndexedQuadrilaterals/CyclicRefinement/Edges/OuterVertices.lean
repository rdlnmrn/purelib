module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges.Outer
import Purelib.Data.Fin
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega

/-! # Original inner and outer vertices of the saved cyclic refinement -/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement

open Purelib.Data
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Topology.Polygon

variable {count : Nat} {positive : 0 < count} {interior : Nat}

/-- Every retained vertex is an unchanged inner label or an actual outer-word source.

The retained original outer vertices occur at the first native fan of
their predecessor row. Each genuinely new middle vertex occurs at the
native reversed fan of its own original row.
-/
public theorem inner_or_outer_source (rows : CyclicOuterRefinement positive interior)
    (vertex : Fin (refinedVertexCount count interior)) :
    (∃ inner : Fin count, vertex = retainVertex interior (innerIndex inner)) ∨
      vertex ∈ (refinedOuterBoundary positive interior).map Stokes.OrientedEdge.start := by
  let rowStart (index : Fin count) (fan : Fin (interior + 1)) :=
    let row := rows.row index
    ((row.patch.1 (Fin.cast row.faceCount.symm fan.castSucc)).edge 0).start
  have member (index : Fin count) (fan : Fin (interior + 1)) :
      rowStart index fan ∈ (refinedOuterBoundary positive interior).map Stokes.OrientedEdge.start :=
    Map.mem_map_of_mem (rows.row_fan_edge_mem index fan)
  rcases Fin.addCases_split (leftSize := 2 * count) (rightSize := interior * count) vertex with
    ⟨old, oldRead⟩ | ⟨code, codeRead⟩
  · rcases Fin.addCases_split (leftSize := count) (rightSize := count)
      (Fin.cast (Nat.two_mul count) old) with ⟨outer, outerRead⟩ | ⟨inner, innerRead⟩
    · let index := Predecessor.cyclicPredecessor positive outer
      let fan : Fin (interior + 1) := ⟨0, Nat.succ_pos _⟩
      have oldVertex : vertex = retainVertex interior (outerIndex outer) := by
        apply Fin.ext
        exact (congrArg Fin.val oldRead).trans (congrArg (fun value : Fin (count + count) => value.val) outerRead)
      have read := row_face_read (rows.row index) fan.castSucc
      have front : fan.castSucc.val < interior + 1 := fan.isLt
      have zero : fan.castSucc.val = 0 := rfl
      rewrite [dite_eq_left front, dite_eq_left zero] at read
      have same : rowStart index fan = vertex :=
        (congrArg Stokes.OrientedTriangle.first read).trans
          ((congrArg (fun item => retainVertex interior (outerIndex item))
            (Successor.successor_predecessor positive outer)).trans oldVertex.symm)
      exact .inr (same ▸ member index fan)
    · refine .inl ⟨inner, Fin.ext ?_⟩
      exact (congrArg Fin.val oldRead).trans (congrArg (fun value : Fin (count + count) => value.val) innerRead)
  · have available : 0 < interior := by
      cases interior with
      | zero => exact (Nat.not_lt_zero _
          (code.isLt.trans_eq (Nat.zero_mul count))).elim
      | succ width => exact Nat.zero_lt_succ width
    let index := Code.first available code
    let middle := Code.second available code
    let fan : Fin (interior + 1) := ⟨interior - middle.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    have middleBound := middle.isLt
    have fanNotZero : fan.castSucc.val ≠ 0 := by
      change interior - (middle : Nat) ≠ 0
      omega0
    have oldVertex : vertex = outerMiddle index middle :=
      codeRead.trans (Fin.ext (congrArg (fun value : Fin (interior * count) => 2 * count + value.val)
        (Code.encode_decode available code).symm))
    have reading := row_face_read (rows.row index) fan.castSucc
    have front : fan.castSucc.val < interior + 1 := fan.isLt
    rewrite [dite_eq_left front, dite_eq_right fanNotZero] at reading
    have firstRead := congrArg Stokes.OrientedTriangle.first reading
    have quantified {position : Fin interior} (scalar : position.val = interior - fan.val) :
        position = middle := by
      apply Fin.ext
      rewrite [scalar]
      change interior - (interior - middle.val) = middle.val
      omega0
    have same : rowStart index fan = vertex :=
      firstRead.trans ((congrArg (outerMiddle index) (quantified rfl)).trans oldVertex.symm)
    exact .inr (same ▸ member index fan)

end Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement
