module

public import Purelib.Topology.Chain.PathBoundary
public import Purelib.Data.Fin.Cyclic.Predecessor
public import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.OfFn.Basic

/-! Bounded readbacks of a closed finite path retain every cyclic endpoint
equality, including the final occurrence's return to the original first.
-/

namespace Purelib.Topology.Chain.PathBoundary.PathEndpoints

open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin (Bijection)
open Purelib.Data.List

universe u v

variable {Vertex : Type u} {EdgeLabel : Type v} {edgeStart edgeFinish : EdgeLabel → Vertex}

/-- The initial bounded occurrence starts at the original path's retained first vertex. -/
public theorem get_first {edges : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges start finish) (index : Fin edges.length)
    (first : index.val = 0) : edgeStart (edges[index.val]'index.isLt) = start := by
  cases path with
  | nil point => exact Fin.elim0 index
  | cons tail =>
      rcases index with ⟨index, bounded⟩
      cases first
      rfl

/-- Two consecutive bounded occurrences in the original path meet at the same retained endpoint. -/
public theorem get_adjacent {edges : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges start finish) (index : Nat) (bound : index + 1 < edges.length) :
    edgeFinish (edges[index]'(Nat.lt_trans (Nat.lt_succ_self index) bound)) =
      edgeStart (edges[index + 1]'bound) := by
  induction path generalizing index with
  | nil point => exact (Nat.not_lt_zero _ bound).elim
  | @cons edge remaining finish tail ih =>
      cases index with
      | zero =>
          cases remaining with
          | nil => exact (Nat.lt_irrefl 1 bound).elim
          | cons next rest => exact tail.cons_start
      | succ index => exact ih index (Nat.lt_of_succ_lt_succ bound)

/-- The last bounded occurrence finishes at the original path's retained final vertex. -/
public theorem get_last {edges : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges start finish) (index : Fin edges.length)
    (last : index.val + 1 = edges.length) : edgeFinish (edges[index.val]'index.isLt) = finish := by
  induction path with
  | nil point => exact Fin.elim0 index
  | @cons edge remaining finish tail ih =>
      rcases index with ⟨index, bound⟩
      cases index with
      | zero =>
          cases remaining with
          | nil => exact tail.nil_eq
          | cons next rest => exact Nat.noConfusion (Nat.succ.inj last)
      | succ index =>
          exact ih ⟨index, Nat.lt_of_succ_lt_succ bound⟩ (Nat.succ.inj last)

/-- Every bounded original edge of a nonempty closed path meets its actual cyclic successor. -/
public theorem cyclic_get {edges : List EdgeLabel} {anchor : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges anchor anchor) (positive : 0 < edges.length)
    (index : Fin edges.length) :
    edgeFinish (edges[index.val]'index.isLt) = edgeStart
      (edges[(Successor.cyclicSuccessor positive index).val]'
        (Successor.cyclicSuccessor positive index).isLt) := by
  have first : anchor = edgeStart (edges[0]'positive) := by
    cases path with
    | nil point => exact (Nat.lt_irrefl 0 positive).elim
    | cons tail => rfl
  unfold Successor.cyclicSuccessor
  split
  · rename_i below
    exact get_adjacent path index.val below
  · rename_i notBelow
    have last : index.val + 1 = edges.length := Nat.le_antisymm index.isLt (Nat.le_of_not_gt notBelow)
    exact (get_last path index last).trans first

/-- An original closed path certifies meetings at every original cyclic occurrence.

Interior occurrences use the exact neighboring reads; the last takes the
retained closed endpoint back to the original first occurrence.
-/
public theorem closed_successor {word : List EdgeLabel} {base : Vertex}
    (path : PathEndpoints edgeStart edgeFinish word base base) (nonempty : 0 < word.length)
    (index : Fin word.length) :
    edgeFinish (word.get index) = edgeStart (word.get (Predecessor.cyclicSuccessor nonempty index)) := by
  exact cyclic_get path nonempty index

/-- A retained cyclic endpoint law closes the same materialized finite edge family at its original first source. -/
public theorem ofFn_cyclic {count : Nat} (positive : 0 < count) (edgeAt : Fin count → EdgeLabel)
    (continuous : ∀ index, edgeFinish (edgeAt index) =
      edgeStart (edgeAt (Successor.cyclicSuccessor positive index))) :
    PathEndpoints edgeStart edgeFinish (List.ofFn edgeAt)
      (edgeStart (edgeAt ⟨0, positive⟩)) (edgeStart (edgeAt ⟨0, positive⟩)) := by
  cases count with
  | zero => exact (Nat.lt_irrefl 0 positive).elim
  | succ count =>
      have adjacent : ∀ index : Fin count,
          edgeFinish (edgeAt index.castSucc) = edgeStart (edgeAt index.succ) := by
        intro index
        have joined := continuous index.castSucc
        rewrite [Successor.cyclicSuccessor_castSucc] at joined
        exact joined
      have path := pathEndpoints_ofFn edgeStart edgeFinish edgeAt adjacent
      have closes := continuous (Fin.last count)
      rewrite [Successor.cyclicSuccessor_last] at closes
      exact path.castFinish closes

/-- The same stored first-return orbit is a closed path of its original finite bijection. -/
public theorem ofOrbit {count : Nat} (matching : Bijection count count) (base : Fin count)
    (orbit : matching.Orbit base) :
    PathEndpoints (fun index => index) matching.forward orbit.labels base base := by
  have path := PathEndpoints.ofFn_cyclic (edgeStart := fun index => index) (edgeFinish := matching.forward)
    orbit.labels_positive orbit.get orbit.successor
  have stored : List.ofFn orbit.get = orbit.labels := OfFn.Basic.ofFn_getElem orbit.labels
  have actual := stored ▸ path
  exact (actual.castStart orbit.first).castFinish orbit.first

/-- The original increasing finite-index spine is an exact closed path under its same cyclic successor. -/
public theorem cyclic_indices {count : Nat} (positive : 0 < count) :
    PathEndpoints (fun index : Fin count => index) (Successor.cyclicSuccessor positive)
      (List.ofFn fun index : Fin count => index) ⟨0, positive⟩ ⟨0, positive⟩ := by
  cases count with
  | zero => exact (Nat.lt_irrefl 0 positive).elim
  | succ count =>
      have path := pathEndpoints_ofFn (fun index : Fin (count + 1) => index)
        (Successor.cyclicSuccessor positive) (fun index : Fin (count + 1) => index)
        (fun index => Successor.cyclicSuccessor_castSucc positive index)
      exact path.castFinish (Successor.cyclicSuccessor_last positive)

/-- Paths avoiding their final source vertex agree when each shared source determines its edge.

Both paths have the same endpoints. Their finite tails avoid the final
vertex, so source-determined edges force equal ordered words without an
early return or an additional traversal.
-/
private theorem eq_of_source_injective {left right : List EdgeLabel} {start finish : Vertex}
    (leftPath : PathEndpoints edgeStart edgeFinish left start finish)
    (rightPath : PathEndpoints edgeStart edgeFinish right start finish)
    (sources : ∀ first ∈ left, ∀ last ∈ right, edgeStart first = edgeStart last → first = last)
    (leftFresh : finish ∉ left.map edgeStart) (rightFresh : finish ∉ right.map edgeStart) : left = right := by
  induction leftPath generalizing right with
  | nil point =>
      cases right with
      | nil => rfl
      | cons head tail =>
          exact (rightFresh (rightPath.cons_start.symm ▸ List.mem_cons_self)).elim
  | @cons head remaining finish tail previous =>
      cases right with
      | nil => exact (leftFresh (rightPath.nil_eq ▸ List.mem_cons_self)).elim
      | cons other rest =>
          have same := sources head List.mem_cons_self other List.mem_cons_self rightPath.cons_start
          cases same
          have tails := previous rightPath.cons_tail
            (fun first member last lastMember equal => sources first (List.mem_cons_of_mem _ member)
              last (List.mem_cons_of_mem _ lastMember) equal)
            (fun member => leftFresh (List.mem_cons_of_mem _ member))
            (fun member => rightFresh (List.mem_cons_of_mem _ member))
          exact congrArg (List.cons head) tails

/-- Simple nonempty closed paths at the same anchor agree when each common source determines its edge.

Removing the common first edge leaves two paths that avoid their final
source vertex. Their endpoint and source certificates determine every
remaining edge in order, including the common final return.
-/
public theorem closed_eq_of_source_injective {left right : List EdgeLabel} {anchor : Vertex}
    (leftPath : PathEndpoints edgeStart edgeFinish left anchor anchor)
    (rightPath : PathEndpoints edgeStart edgeFinish right anchor anchor)
    (leftPositive : 0 < left.length) (rightPositive : 0 < right.length)
    (leftSimple : (left.map edgeStart).Nodup) (rightSimple : (right.map edgeStart).Nodup)
    (sources : ∀ first ∈ left, ∀ last ∈ right, edgeStart first = edgeStart last → first = last) :
    left = right := by
  cases left with
  | nil => exact (Nat.not_lt_zero _ leftPositive).elim
  | cons head tail =>
      cases right with
      | nil => exact (Nat.not_lt_zero _ rightPositive).elim
      | cons other rest =>
          have same := sources head List.mem_cons_self other List.mem_cons_self
            (leftPath.cons_start.symm.trans rightPath.cons_start)
          cases same
          have anchorEq := leftPath.cons_start
          exact congrArg (List.cons head) (eq_of_source_injective leftPath.cons_tail rightPath.cons_tail
            (fun first member last lastMember equal => sources first (List.mem_cons_of_mem _ member)
              last (List.mem_cons_of_mem _ lastMember) equal)
            (fun member => (List.pairwise_cons.mp leftSimple).1 anchor member anchorEq.symm)
            (fun member => (List.pairwise_cons.mp rightSimple).1 anchor member anchorEq.symm))

end Purelib.Topology.Chain.PathBoundary.PathEndpoints
