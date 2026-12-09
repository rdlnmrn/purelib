module

public import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Bijection

/-!
# Cyclic readback of retained structural boundary words

The original structural path has one edge from each retained source. Its
final occurrence returns to the supplied terminal. Closing to the original
anchor identifies this same ordered list with the indexed cyclic edge
table, without materializing another vertex bank or reordering occurrences.
-/

public section

namespace Purelib.Topology.Polygon.Stokes.VertexWord

open Purelib.Data renaming Vector → Vec
open Purelib.Data.List
open Purelib.Data.Fin.Cyclic

variable {vertexCount size : Nat}

/-- The structural path reads each original source once and closes its last occurrence to the retained terminal. -/
private theorem pathEdges_eq_ofFn (terminal start : Fin vertexCount) (values : Vec (Fin vertexCount) size) :
    pathEdges terminal start values =
      List.ofFn fun index : Fin (size + 1) =>
        (⟨(Vec.cons start values) index,
          if before : index.val < size then values ⟨index.val, before⟩ else terminal⟩ :
            OrientedEdge vertexCount) := by
  induction values generalizing start with
  | nil => rfl
  | @cons size next remaining previous =>
      rewrite [pathEdges, OfFn.Basic.ofFn_succ]
      change ⟨start, next⟩ :: pathEdges terminal next remaining = ⟨start, next⟩ :: _
      apply congrArg (List.cons (⟨start, next⟩ : OrientedEdge vertexCount))
      apply Eq.trans (previous next)
      apply OfFn.Basic.ofFn_congr
      rintro ⟨index, bound⟩
      apply congrArg (fun finish =>
        (⟨(Vec.cons next remaining) ⟨index, bound⟩, finish⟩ : OrientedEdge vertexCount))
      change (if before : index < size then remaining ⟨index, before⟩ else terminal) =
        (if before : index + 1 < size + 1 then
          (Vec.cons next remaining) ⟨index + 1, before⟩ else terminal)
      by_cases before : index < size
      · have shifted : index + 1 < size + 1 := Nat.succ_lt_succ before
        rewrite [dite_eq_left before, dite_eq_left shifted]
        rfl
      · have shifted : ¬index + 1 < size + 1 := fun bound => before (Nat.lt_of_succ_lt_succ bound)
        rewrite [dite_eq_right before, dite_eq_right shifted]
        rfl

/-- The original anchored boundary is exactly its ordered table of cyclic successor edges.

Every bounded occurrence keeps its original vertex label and successor.
The final occurrence wraps to the same anchor. The equality preserves
the complete list order, including a one-vertex cycle and repeated labels.
-/
theorem boundary_eq_ofFn (positive : 0 < size + 1) (values : Vec (Fin vertexCount) (size + 1)) :
    boundary values = List.ofFn fun index : Fin (size + 1) =>
      (⟨values index, values (Successor.cyclicSuccessor positive index)⟩ : OrientedEdge vertexCount) := by
  cases values with
  | cons anchor remaining =>
      change pathEdges anchor anchor remaining = _
      apply Eq.trans (pathEdges_eq_ofFn anchor anchor remaining)
      apply OfFn.Basic.ofFn_congr
      rintro ⟨index, bound⟩
      apply congrArg (fun finish =>
        (⟨(Vec.cons anchor remaining) ⟨index, bound⟩, finish⟩ : OrientedEdge vertexCount))
      by_cases before : index < size
      · have shifted : index + 1 < size + 1 := Nat.succ_lt_succ before
        rewrite [Successor.cyclicSuccessor, dite_eq_left shifted, dite_eq_left before]
        rfl
      · have shifted : ¬index + 1 < size + 1 := fun bound => before (Nat.lt_of_succ_lt_succ bound)
        rewrite [Successor.cyclicSuccessor, dite_eq_right shifted, dite_eq_right before]
        rfl

/-- A simple original cyclic word with at least three occurrences contains no boundary edge and its reverse.

Both boundary memberships retain their original bounded source positions.
Injectivity of the same word identifies the reversed endpoints with two
successive original positions. Their return after two steps contradicts
the original successor cycle's least positive return length.
-/
theorem reverse_not_mem_boundary (values : Vec (Fin vertexCount) (size + 1))
    (atLeastThree : 3 ≤ size + 1) (injective : Function.Injective (fun index => values index))
    (edge : OrientedEdge vertexCount) (member : edge ∈ boundary values) :
    edge.reverse ∉ boundary values := by
  let positive := Nat.zero_lt_succ size
  intro reversed
  rewrite [boundary_eq_ofFn positive values] at member reversed
  obtain ⟨first, firstRead⟩ := OfFn.Basic.mem_ofFn.mp member
  obtain ⟨last, lastRead⟩ := OfFn.Basic.mem_ofFn.mp reversed
  have lastIndex : last = Successor.cyclicSuccessor positive first := injective
    ((congrArg OrientedEdge.start lastRead).trans
      ((OrientedEdge.reverse_start edge).trans (congrArg OrientedEdge.finish firstRead).symm))
  have firstIndex : Successor.cyclicSuccessor positive last = first := injective
    ((congrArg OrientedEdge.finish lastRead).trans
      ((OrientedEdge.reverse_finish edge).trans (congrArg OrientedEdge.start firstRead).symm))
  have returned : Successor.cyclicSuccessor positive
      (Successor.cyclicSuccessor positive first) = first :=
    (congrArg (Successor.cyclicSuccessor positive) lastIndex.symm).trans firstIndex
  exact (Successor.bijection_isSingleCycle positive).no_early_return first 2 (by decide)
    (Nat.lt_of_lt_of_le (by decide : (2 : Nat) < 3) atLeastThree) returned

/-- The boundary of a simple original word with at least three occurrences has no reversed pair.

Global absence of each retained edge's reverse supplies every ordered
pair relation. A direct structural proof assembles the original list's
pairwise certificate, preserving its complete occurrence order.
-/
theorem boundary_reduced (values : Vec (Fin vertexCount) (size + 1))
    (atLeastThree : 3 ≤ size + 1) (injective : Function.Injective (fun index => values index)) :
    (boundary values).Pairwise (fun first last => first ≠ last.reverse) := by
  have assemble (edges : List (OrientedEdge vertexCount)) :
      (∀ first ∈ edges, ∀ last ∈ edges, first ≠ last.reverse) →
        edges.Pairwise (fun first last => first ≠ last.reverse) := by
    induction edges with
    | nil => exact fun _related => .nil
    | cons head tail previous =>
      intro related
      exact .cons
        (fun last member => related head List.mem_cons_self last
          (List.mem_cons_of_mem head member))
        (previous (fun first firstMember last lastMember => related first
          (List.mem_cons_of_mem head firstMember) last (List.mem_cons_of_mem head lastMember)))
  apply assemble
  intro first firstMember last lastMember same
  exact reverse_not_mem_boundary values atLeastThree injective last lastMember
    (Eq.mp (congrArg (fun edge => edge ∈ boundary values) same) firstMember)

end Purelib.Topology.Polygon.Stokes.VertexWord
