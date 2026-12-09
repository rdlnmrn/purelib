module

public import Purelib.Data.Fin.Bijection.Iteration
public import Purelib.Data.Fin.Bijection.Cycle
public import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Data.Fin.Cyclic.Predecessor
public import Purelib.Data.List.Path
import Purelib.Data.List.Chain
import Purelib.Data.Fin.Cardinality
import Purelib.Data.Nat.Subtraction
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Reverse
import Purelib.Data.List.Permutation
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.GetD
import Purelib.Data.List.Append
import Purelib.Data.List.Prefix.Take
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Stored first-return orbits of finite bijections

The original forward map is followed once per step, retaining each original
index in a reverse accumulator. A first return closes the actual stored orbit.
The finite injection bound excludes exhausting all original indices without
a return; no inverse or enumeration is selected by choice.
-/

public section

namespace Purelib.Data.Fin.Bijection

open Purelib.Data.Nat
open Purelib.Data.List
open Purelib.Data.Fin.Cyclic

variable {count : Nat}

/-- Equal forward readings at two ordered times give a return at their actual time difference. -/
theorem return_of_iterate_eq (bijection : Bijection count count) (start : Fin count) (first second : Nat)
    (ordered : first ≤ second) (same : iterateForward bijection first start = iterateForward bijection second start) :
    iterateForward bijection (second - first) start = start := by
  apply iterateForward_injective bijection first
  have split := Subtraction.sub_add_cancel ordered
  rewrite [← iterateForward_add, split]
  exact same.symm

/-- An original starting index cannot avoid a return at every positive time up to the original finite size. -/
theorem return_within_count (bijection : Bijection count count) (start : Fin count)
    (missing : ∀ steps, 0 < steps → steps < count + 1 → iterateForward bijection steps start ≠ start) : False := by
  let readings : Fin (count + 1) → Fin count := fun step => iterateForward bijection step.val start
  have injective : Function.Injective readings := by
    intro first second same
    by_cases equal : first.val = second.val
    · exact Fin.ext equal
    · have firstBound := first.isLt
      have secondBound := second.isLt
      by_cases ordered : first.val < second.val
      · have returned := return_of_iterate_eq bijection start first.val second.val (Nat.le_of_lt ordered) same
        exact False.elim (missing (second.val - first.val) (by omega0) (by omega0) returned)
      · have returned := return_of_iterate_eq bijection start second.val first.val (by omega0) same.symm
        exact False.elim (missing (first.val - second.val) (by omega0) (by omega0) returned)
  have bound := Purelib.Data.Fin.Cardinality.fin_card_le_of_injective_direct readings injective
  exact Nat.not_succ_le_self count bound

set_option genInjectivity false in
/-- A cached original orbit has its actual first-return length and every original ordered index.

The pointwise iteration table specifies the retained list. Minimality excludes
an earlier positive return, and the original finite size bounds the period. -/
structure Orbit (bijection : Bijection count count) (start : Fin count) where
  /-- The actual positive first-return time. -/
  length : Nat
  /-- The retained period is positive. -/
  positive : 0 < length
  /-- The period does not exceed the original finite carrier size. -/
  bounded : length ≤ count
  /-- The original indices visited in order, stored once. -/
  nodes : List (Fin count)
  /-- The stored list is exactly the original forward-iteration table. -/
  nodes_eq : nodes = List.ofFn (fun index : Fin length => iterateForward bijection index.val start)
  /-- The next original step after the final stored entry returns to the same original start. -/
  returned : iterateForward bijection length start = start
  /-- No earlier positive time returns to the original start. -/
  minimal : ∀ steps, 0 < steps → steps < length → iterateForward bijection steps start ≠ start

constructive_injectivity Orbit

namespace Orbit

variable {bijection : Bijection count count} {start : Fin count}

/-- The original forward table has no positive return before this displayed prefix length. -/
@[expose] def NoReturnBefore (bijection : Bijection count count) (start : Fin count) (length : Nat) : Prop :=
  ∀ steps, 0 < steps → steps < length → iterateForward bijection steps start ≠ start

/-- Extending an actual cached prefix preserves its exact original forward-table readback. -/
theorem extend_trace (bijection : Bijection count count) (start current : Fin count) (steps : Nat)
    (trace : List (Fin count))
    (trace_eq : trace.reverse = List.ofFn (fun index : Fin steps => iterateForward bijection index.val start))
    (current_eq : current = iterateForward bijection steps start) :
    (current :: trace).reverse = List.ofFn (fun index : Fin (steps + 1) =>
      iterateForward bijection index.val start) := by
  rewrite [Reverse.reverse_cons, trace_eq, OfFn.Basic.ofFn_succ_last]
  have priorTable := OfFn.Basic.ofFn_congr (left := fun index : Fin steps =>
    iterateForward bijection index.castSucc.val start) (right := fun index =>
      iterateForward bijection index.val start) (fun _ => rfl)
  rewrite [priorTable, current_eq]
  rfl

/-- Complete the original first-return orbit from a cached current index and certified original visited prefix.

The remaining fuel is tied to the original finite carrier size. Each original
forward step extends the same retained trace; complete exhaustion contradicts
the constructive finite injection bound. -/
@[expose] def ofPrefix (bijection : Bijection count count) (start : Fin count) :
    (fuel steps : Nat) → (current : Fin count) → (trace : List (Fin count)) →
    0 < steps → steps + fuel = count + 1 → current = iterateForward bijection steps start →
    trace.reverse = List.ofFn (fun index : Fin steps => iterateForward bijection index.val start) →
    NoReturnBefore bijection start steps →
    Orbit bijection start
  | 0, steps, _, _, _, bound, _, _, missing => False.elim (return_within_count bijection start (by
      have same : steps = count + 1 := by rewrite [Nat.add_zero] at bound; exact bound
      rewrite [← same]
      exact missing))
  | fuel + 1, steps, current, trace, positive, bound, current_eq, trace_eq, missing =>
      if returned : current = start then
        ⟨steps, positive, by omega0, trace.reverse, trace_eq,
          current_eq.symm.trans returned, missing⟩
      else
        ofPrefix bijection start fuel (steps + 1) (bijection.forward current) (current :: trace)
          (Nat.zero_lt_succ steps) (by omega0)
          (congrArg bijection.forward current_eq)
          (extend_trace bijection start current steps trace trace_eq current_eq)
          (by
            intro time positiveTime before
            by_cases earlier : time < steps
            · exact missing time positiveTime earlier
            · have same : time = steps := by omega0
              cases same
              exact fun equal => returned (current_eq.trans equal))

/-- Construct the actual first-return orbit of an original finite bijection.

The original forward map is evaluated once per visited step. Its actual stored
trace supplies the returned list; exhausted full-carrier search contradicts
the constructive finite injection bound. -/
@[expose] def ofPermutation (bijection : Bijection count count) (start : Fin count) : Orbit bijection start :=
  ofPrefix bijection start count 1 (bijection.forward start) [start] (by decide)
      (Nat.add_comm 1 count) rfl rfl (by
        intro time positive before
        omega0)

/-- The actual retained orbit list has the same length as its certified first-return period. -/
theorem nodes_length (orbit : Orbit bijection start) : orbit.nodes.length = orbit.length :=
  (congrArg List.length orbit.nodes_eq).trans OfFn.Basic.length_ofFn

/-- The retained first-return orbit has no repeated original indices. -/
theorem nodes_unique (orbit : Orbit bijection start) : orbit.nodes.Nodup := by
  rewrite [orbit.nodes_eq]
  apply OfFn.Nodup.nodup_ofFn_of_injective
  intro first second same
  by_cases equal : first.val = second.val
  · exact Fin.ext equal
  · have firstBound := first.isLt
    have secondBound := second.isLt
    by_cases ordered : first.val < second.val
    · have returned := return_of_iterate_eq bijection start first.val second.val (Nat.le_of_lt ordered) same
      exact False.elim (orbit.minimal (second.val - first.val) (by omega0) (by omega0) returned)
    · have returned := return_of_iterate_eq bijection start second.val first.val (by omega0) same.symm
      exact False.elim (orbit.minimal (first.val - second.val) (by omega0) (by omega0) returned)

/-- Read the same retained original orbit entry at its bounded period coordinate. -/
@[expose] def node (orbit : Orbit bijection start) (index : Fin orbit.length) : Fin count :=
  orbit.nodes[index.val]'(orbit.nodes_length.symm ▸ index.isLt)

/-- Every original bounded orbit reading agrees with its certified forward iteration. -/
theorem node_eq (orbit : Orbit bijection start) (index : Fin orbit.length) :
    orbit.node index = iterateForward bijection index.val start := by
  unfold node
  have located := List.getElem_of_eq (i := index.val) orbit.nodes_eq (orbit.nodes_length.symm ▸ index.isLt)
  exact located.trans (OfFn.Basic.getElem_ofFn _ index (by
    rewrite [OfFn.Basic.length_ofFn]
    exact index.isLt))

/-- The first retained orbit entry is the original start. -/
theorem node_zero (orbit : Orbit bijection start) : orbit.node ⟨0, orbit.positive⟩ = start :=
  orbit.node_eq ⟨0, orbit.positive⟩

/-- Membership in the stored orbit is witnessed by an actual bounded period coordinate. -/
theorem mem_nodes (orbit : Orbit bijection start) (entry : Fin count) :
    entry ∈ orbit.nodes ↔ ∃ index : Fin orbit.length, orbit.node index = entry := by
  constructor
  · intro member
    have table := member
    rewrite [orbit.nodes_eq] at table
    rcases OfFn.Basic.mem_ofFn.mp table with ⟨index, same⟩
    exact ⟨index, (orbit.node_eq index).trans same⟩
  · rintro ⟨index, same⟩
    rewrite [← same]
    exact List.getElem_mem _

/-- The same original start occurs in its retained first-return orbit. -/
theorem start_mem (orbit : Orbit bijection start) : start ∈ orbit.nodes :=
  (orbit.mem_nodes start).mpr ⟨⟨0, orbit.positive⟩, orbit.node_zero⟩

/-- Advance one retained period coordinate, wrapping the final coordinate to its original first entry. -/
@[expose] def nextIndex (orbit : Orbit bijection start) (index : Fin orbit.length) : Fin orbit.length :=
  if following : index.val + 1 < orbit.length then ⟨index.val + 1, following⟩ else ⟨0, orbit.positive⟩

/-- Retreat one retained period coordinate with the original owned cyclic predecessor. -/
@[expose] def previousIndex (orbit : Orbit bijection start) (index : Fin orbit.length) : Fin orbit.length :=
  Predecessor.cyclicPredecessor orbit.positive index

/-- Advancing after retreating restores the same retained orbit coordinate. -/
theorem next_previousIndex (orbit : Orbit bijection start) (index : Fin orbit.length) :
    orbit.nextIndex (orbit.previousIndex index) = index := by
  apply Fin.ext
  unfold nextIndex previousIndex Predecessor.cyclicPredecessor
  split
  · rename_i zero
    dsimp only
    split
    · rename_i following
      change orbit.length - 1 + 1 < orbit.length at following
      have positive := orbit.positive
      omega0
    · exact zero.symm
  · rename_i nonzero
    dsimp only
    split
    · change index.val - 1 + 1 = index.val
      omega0
    · rename_i terminal
      change ¬ index.val - 1 + 1 < orbit.length at terminal
      have bound := index.isLt
      omega0

/-- The actual original forward step reads the next entry of the same retained orbit cycle. -/
theorem node_nextIndex (orbit : Orbit bijection start) (index : Fin orbit.length) :
    orbit.node (orbit.nextIndex index) = bijection.forward (orbit.node index) := by
  rewrite [orbit.node_eq, orbit.node_eq]
  unfold nextIndex
  split
  · exact (iterateForward_succ bijection index.val start).symm
  · rename_i terminal
    have bound := index.isLt
    have last : index.val + 1 = orbit.length := by omega0
    change start = bijection.forward (iterateForward bijection index.val start)
    rewrite [← iterateForward_succ, last]
    exact orbit.returned.symm

/-- Forward movement preserves membership in the same actual stored original orbit. -/
theorem forward_closed (orbit : Orbit bijection start) {entry : Fin count} (member : entry ∈ orbit.nodes) :
    bijection.forward entry ∈ orbit.nodes := by
  rcases (orbit.mem_nodes entry).mp member with ⟨index, same⟩
  exact (orbit.mem_nodes _).mpr ⟨orbit.nextIndex index, (orbit.node_nextIndex index).trans
    (congrArg bijection.forward same)⟩

/-- Backward movement preserves membership in the same actual stored original orbit. -/
theorem backward_closed (orbit : Orbit bijection start) {entry : Fin count} (member : entry ∈ orbit.nodes) :
    bijection.backward entry ∈ orbit.nodes := by
  rcases (orbit.mem_nodes entry).mp member with ⟨index, same⟩
  have next := orbit.node_nextIndex (orbit.previousIndex index)
  rewrite [orbit.next_previousIndex, same] at next
  have recovered := congrArg bijection.backward next
  rewrite [bijection.backward_forward] at recovered
  exact (orbit.mem_nodes _).mpr ⟨orbit.previousIndex index, recovered.symm⟩

/-- The original forward map permutes the same retained first-return orbit nodes.

The stored inverse map gives a predecessor for every actual node. Original
closure and duplicate-freeness therefore supply the permutation without
recomputing an orbit or selecting any new occurrence data.
-/
theorem nodes_forward_permutation (orbit : Orbit bijection start) :
    List.Perm (orbit.nodes.map bijection.forward) orbit.nodes := by
  apply Permutation.of_nodup_mem_iff
    (Nodup.nodup_map_of_injective bijection.forward_injective orbit.nodes_unique) orbit.nodes_unique
  intro entry
  constructor
  · intro mapped
    rcases Map.mem_map.mp mapped with ⟨source, member, equal⟩
    exact equal ▸ orbit.forward_closed member
  · intro member
    exact Map.mem_map.mpr ⟨bijection.backward entry, orbit.backward_closed member,
      bijection.forward_backward entry⟩

/-- An original finite forward iterate belongs to the same retained orbit exactly when its starting entry does.

Stored forward and backward closure transport the actual membership
one step at a time. No component representative or replacement orbit
is selected, and the original retained node list remains unchanged.
-/
theorem iterate_mem_iff (orbit : Orbit bijection start) (steps : Nat) (entry : Fin count) :
    iterateForward bijection steps entry ∈ orbit.nodes ↔ entry ∈ orbit.nodes := by
  induction steps with
  | zero => exact Iff.rfl
  | succ steps retained =>
      constructor
      · intro member
        have previous := orbit.backward_closed member
        change bijection.backward (bijection.forward (iterateForward bijection steps entry)) ∈ orbit.nodes at previous
        rewrite [bijection.backward_forward] at previous
        exact retained.mp previous
      · intro member
        exact orbit.forward_closed (retained.mpr member)

/-- A genuinely shared retained node puts the other original orbit's start in the same original node list.

The second stored node has its actual finite-iteration readback. Backward
closure in the first original orbit recovers that exact original start;
no equality of orbit records or projected values is assumed.
-/
theorem mem_of_common (orbit : Orbit bijection start) {otherStart : Fin count}
    (other : Orbit bijection otherStart) (entry : Fin count)
    (member : entry ∈ orbit.nodes) (shared : entry ∈ other.nodes) : otherStart ∈ orbit.nodes := by
  obtain ⟨index, located⟩ := (other.mem_nodes entry).mp shared
  have actual := member
  rewrite [← located] at actual
  rewrite [other.node_eq] at actual
  exact (orbit.iterate_mem_iff index.val otherStart).mp actual

/-- Read a cyclically shifted coordinate in the same original retained orbit period.

The actual cut is the final entry of the shifted order. The suffix after
that occurrence precedes the retained prefix; both scalar branches stay
within the original positive period.
-/
def indexAfter (orbit : Orbit bijection start) (cut index : Fin orbit.length) : Fin orbit.length :=
  if suffix : index.val < orbit.length - (cut.val + 1) then
    ⟨cut.val + 1 + index.val, by have bound := cut.isLt; omega0⟩
  else ⟨index.val - (orbit.length - (cut.val + 1)), by have bound := index.isLt; omega0⟩

/-- The first shifted period coordinate is the actual original successor of the cut. -/
theorem indexAfter_zero (orbit : Orbit bijection start) (cut : Fin orbit.length) :
    orbit.indexAfter cut ⟨0, orbit.positive⟩ = orbit.nextIndex cut := by
  apply Fin.ext
  have bound := cut.isLt
  dsimp only [indexAfter, nextIndex]
  split <;> split <;> dsimp only <;> omega0

/-- The final shifted period coordinate is the actual retained cut occurrence. -/
theorem indexAfter_last (orbit : Orbit bijection start) (cut : Fin orbit.length) :
    orbit.indexAfter cut ⟨orbit.length - 1, by have positive := orbit.positive; omega0⟩ = cut := by
  apply Fin.ext
  have bound := cut.isLt
  have positive := orbit.positive
  dsimp only [indexAfter]
  split <;> dsimp only <;> omega0

/-- Each nonterminal shifted coordinate advances through the original retained orbit cycle. -/
theorem indexAfter_succ (orbit : Orbit bijection start) (cut index : Fin orbit.length)
    (following : index.val + 1 < orbit.length) :
    orbit.indexAfter cut ⟨index.val + 1, following⟩ = orbit.nextIndex (orbit.indexAfter cut index) := by
  apply Fin.ext
  have cutBound := cut.isLt
  have bound := index.isLt
  dsimp only [indexAfter, nextIndex]
  split <;> split <;> dsimp only <;> split <;> dsimp only <;> omega0

/-- Shift the same stored original node list to end at its actual retained cut occurrence.

The original suffix and prefix are read once with drop and take. Their
concatenation retains every original node in cyclic order without
following the bijection again or constructing another orbit.
-/
def nodesAfter (orbit : Orbit bijection start) (cut : Fin orbit.length) : List (Fin count) :=
  let nodes := orbit.nodes
  let suffix := nodes.drop (cut.val + 1)
  let initialPart := nodes.take (cut.val + 1)
  suffix ++ initialPart

/-- The shifted original node list retains the same certified first-return length. -/
theorem nodesAfter_length (orbit : Orbit bijection start) (cut : Fin orbit.length) :
    (orbit.nodesAfter cut).length = orbit.length := by
  have within : cut.val + 1 ≤ orbit.nodes.length := by
    rewrite [orbit.nodes_length]
    exact cut.isLt
  dsimp only [nodesAfter]
  rewrite [Append.length_append, Prefix.Take.length_drop, Prefix.Take.length_take_of_le within,
    orbit.nodes_length]
  have bound := cut.isLt
  omega0

/-- Reading a shifted node returns the same original stored occurrence at its exact shifted period coordinate. -/
theorem nodesAfter_get (orbit : Orbit bijection start) (cut index : Fin orbit.length) :
    (orbit.nodesAfter cut)[index.val]'((orbit.nodesAfter_length cut).symm ▸ index.isLt) =
      orbit.node (orbit.indexAfter cut index) := by
  have within : cut.val + 1 ≤ orbit.nodes.length := by
    rewrite [orbit.nodes_length]
    exact cut.isLt
  have suffixLength : (orbit.nodes.drop (cut.val + 1)).length = orbit.length - (cut.val + 1) :=
    (Prefix.Take.length_drop _ _).trans (congrArg (fun size => size - (cut.val + 1)) orbit.nodes_length)
  have prefixLength := Prefix.Take.length_take_of_le within
  dsimp only [nodesAfter, indexAfter]
  split
  · rename_i suffix
    have suffixBound : index.val < (orbit.nodes.drop (cut.val + 1)).length := suffixLength.symm ▸ suffix
    have originalBound : cut.val + 1 + index.val < orbit.nodes.length := by
      rewrite [orbit.nodes_length]
      have cutBound := cut.isLt
      omega0
    exact (Append.getElem_append_left _ _ index.val suffixBound _).trans
      (getElem_drop _ _ index.val suffixBound originalBound)
  · rename_i initialPart
    have originalBound : index.val - (orbit.length - (cut.val + 1)) < orbit.nodes.length := by
      rewrite [orbit.nodes_length]
      have bound := index.isLt
      omega0
    have prefixBound : index.val - (orbit.length - (cut.val + 1)) <
        (orbit.nodes.take (cut.val + 1)).length := by
      rewrite [prefixLength]
      have bound := index.isLt
      have cutBound := cut.isLt
      omega0
    have offset : (orbit.nodes.drop (cut.val + 1)).length +
        (index.val - (orbit.length - (cut.val + 1))) = index.val := by
      rewrite [suffixLength]
      omega0
    have combined : index.val < (orbit.nodesAfter cut).length := by
      rewrite [orbit.nodesAfter_length]
      exact index.isLt
    have shiftedBound : (orbit.nodes.drop (cut.val + 1)).length +
        (index.val - (orbit.length - (cut.val + 1))) < (orbit.nodesAfter cut).length := offset.symm ▸ combined
    exact (getElem_congr rfl offset.symm combined).trans
      ((Append.getElem_append_right _ _ _ prefixBound shiftedBound).trans
        (getElem_take _ _ _ prefixBound originalBound))

/-- Shifting the stored node list preserves every original occurrence and multiplicity. -/
theorem nodesAfter_permutation (orbit : Orbit bijection start) (cut : Fin orbit.length) :
    List.Perm orbit.nodes (orbit.nodesAfter cut) := by
  have partition : ∀ (nodes : List (Fin count)) (size : Nat), nodes.take size ++ nodes.drop size = nodes := by
    intro nodes
    induction nodes with
    | nil => intro size; cases size <;> rfl
    | cons first remaining retained =>
        intro size
        cases size with
        | zero => rfl
        | succ size => exact congrArg (List.cons first) (retained size)
  have swapped := Permutation.append_swap (orbit.nodes.take (cut.val + 1))
    (orbit.nodes.drop (cut.val + 1)) []
  rewrite [Append.append_nil, Append.append_nil, partition] at swapped
  exact swapped

/-- A shifted node list retains the original first-return orbit's genuine duplicate-freeness. -/
theorem nodesAfter_unique (orbit : Orbit bijection start) (cut : Fin orbit.length) :
    (orbit.nodesAfter cut).Nodup :=
  Permutation.nodup (orbit.nodesAfter_permutation cut) orbit.nodes_unique

/-- Membership in the shifted retained list is exactly membership in the same original orbit. -/
theorem mem_nodesAfter (orbit : Orbit bijection start) (cut : Fin orbit.length) (entry : Fin count) :
    entry ∈ orbit.nodesAfter cut ↔ entry ∈ orbit.nodes :=
  (Permutation.mem_iff (orbit.nodesAfter_permutation cut) entry).symm

/-- The shifted retained node at zero is the actual original node after the cut. -/
theorem nodesAfter_first (orbit : Orbit bijection start) (cut : Fin orbit.length) :
    (orbit.nodesAfter cut)[0]'((orbit.nodesAfter_length cut).symm ▸ orbit.positive) =
      orbit.node (orbit.nextIndex cut) := by
  have first := orbit.nodesAfter_get cut ⟨0, orbit.positive⟩
  rewrite [orbit.indexAfter_zero] at first
  exact first

/-- The shifted retained final node is the same original cut occurrence. -/
theorem nodesAfter_last (orbit : Orbit bijection start) (cut : Fin orbit.length) :
    (orbit.nodesAfter cut)[orbit.length - 1]'((orbit.nodesAfter_length cut).symm ▸
      (show orbit.length - 1 < orbit.length by have positive := orbit.positive; omega0)) = orbit.node cut := by
  have last := orbit.nodesAfter_get cut
    ⟨orbit.length - 1, by have positive := orbit.positive; omega0⟩
  rewrite [orbit.indexAfter_last] at last
  exact last

/-- Each actual nonterminal shifted reading follows the same original retained forward step. -/
theorem nodesAfter_step (orbit : Orbit bijection start) (cut index : Fin orbit.length)
    (following : index.val + 1 < orbit.length) :
    (orbit.nodesAfter cut)[index.val + 1]'((orbit.nodesAfter_length cut).symm ▸ following) =
      bijection.forward ((orbit.nodesAfter cut)[index.val]'((orbit.nodesAfter_length cut).symm ▸ index.isLt)) := by
  have current := orbit.nodesAfter_get cut index
  have next := orbit.nodesAfter_get cut ⟨index.val + 1, following⟩
  rewrite [orbit.indexAfter_succ, orbit.node_nextIndex] at next
  exact next.trans (congrArg bijection.forward current.symm)

/-- The stored cyclic order after a retained cut begins with its actual successor and closes at that cut. -/
theorem nodesAfter_chain (orbit : Orbit bijection start) (cut : Fin orbit.length) :
    (orbit.node cut :: orbit.nodesAfter cut).IsChain (fun first last => bijection.forward first = last) := by
  apply Chain.of_steps
  intro index following
  cases index with
  | mk coordinate bound =>
      cases coordinate with
      | zero =>
          exact ((orbit.nodesAfter_first cut).trans (orbit.node_nextIndex cut)).symm
      | succ coordinate =>
          have nextBound : coordinate + 1 < orbit.length := by
            change coordinate + 1 + 1 < (orbit.nodesAfter cut).length + 1 at following
            rewrite [orbit.nodesAfter_length] at following
            exact Nat.lt_of_succ_lt_succ following
          have currentBound := Nat.lt_trans (Nat.lt_succ_self coordinate) nextBound
          exact (orbit.nodesAfter_step cut ⟨coordinate, currentBound⟩ nextBound).symm

/-- The actual shifted stored orbit ends at its retained cut, independently of the fallback vertex. -/
theorem nodesAfter_terminal (orbit : Orbit bijection start) (cut : Fin orbit.length) (fallback : Fin count) :
    (orbit.nodesAfter cut).getLastD fallback = orbit.node cut := by
  have bound : orbit.length - 1 < orbit.length := by have positive := orbit.positive; omega0
  have located := getElem_eq_getLastD (orbit.nodesAfter cut) (orbit.length - 1)
    ((orbit.nodesAfter_length cut).symm ▸ bound)
    (by rewrite [orbit.nodesAfter_length]; have positive := orbit.positive; omega0) fallback
  exact located.symm.trans (orbit.nodesAfter_last cut)

/-- Materialize one closed dependent path from the same stored original orbit and supplied successor steps.

The retained suffix and prefix determine the order, including the actual
closing step. Each supplied step is adopted once; no new orbit or sequence
of forward-map evaluations replaces the original cached nodes.
-/
def path {Step : Fin count → Fin count → Type _} (orbit : Orbit bijection start)
    (cut : Fin orbit.length) (steps : ∀ source, Step source (bijection.forward source)) :
    Path Step (fun terminal => terminal = orbit.node cut) (orbit.node cut) (orbit.nodesAfter cut) :=
  Path.ofChain (fun first _ same => same ▸ steps first) (orbit.node cut) (orbit.nodesAfter cut)
    (orbit.nodesAfter_chain cut) (orbit.nodesAfter_terminal cut (orbit.node cut))

/-- Observations of the same retained cyclic path follow its actual inverse-indexed target word.

Each target occurrence identifies its genuine previous source through the
same original inverse table. The last target is the stored cut itself,
so the equation includes the actual closing step and preserves its order.
-/
theorem path_readSteps {Step : Fin count → Fin count → Type _} {Beta : Type _}
    (orbit : Orbit bijection start) (cut : Fin orbit.length)
    (steps : ∀ source, Step source (bijection.forward source))
    (read : ∀ {first last}, Step first last → Beta) :
    (orbit.path cut steps).readSteps read =
      (orbit.nodesAfter cut).map (fun target => read (steps (bijection.backward target))) := by
  dsimp only [path]
  apply Path.ofChain_readSteps
  intro first last same
  cases same
  exact (congrArg (fun source => read (steps source)) (bijection.backward_forward first)).symm

/-- Actual inverse readings of the shifted target word retain every original source occurrence exactly once. -/
theorem nodesAfter_inverse_permutation (orbit : Orbit bijection start) (cut : Fin orbit.length) :
    List.Perm ((orbit.nodesAfter cut).map bijection.backward) orbit.nodes := by
  have undone : ∀ entries : List (Fin count),
      (entries.map bijection.forward).map bijection.backward = entries := by
    intro entries
    induction entries with
    | nil => rfl
    | cons first remaining retained =>
        change bijection.backward (bijection.forward first) ::
          (remaining.map bijection.forward).map bijection.backward = first :: remaining
        rewrite [bijection.backward_forward first]
        exact congrArg (List.cons first) retained
  have inverse := Permutation.map bijection.backward orbit.nodes_forward_permutation
  rewrite [undone orbit.nodes] at inverse
  exact (Permutation.map bijection.backward (orbit.nodesAfter_permutation cut)).symm.trans inverse.symm

variable {matching : Bijection count count} {base : Fin count}

/-- Read the same stored original orbit labels without running the forward scan again. -/
@[expose] def labels (orbit : matching.Orbit base) : List (Fin count) := orbit.nodes

/-- The stored orbit has at least one original label. -/
theorem labels_positive (orbit : matching.Orbit base) : 0 < orbit.labels.length :=
  orbit.nodes_length.symm ▸ orbit.positive

/-- The first positive return uses at most the original finite carrier size. -/
theorem length_le (orbit : matching.Orbit base) : orbit.labels.length ≤ count :=
  orbit.nodes_length.symm ▸ orbit.bounded

/-- The stored orbit's final actual forward step returns to the same original base label. -/
theorem returns (orbit : matching.Orbit base) : iterateForward matching orbit.labels.length base = base :=
  orbit.nodes_length.symm ▸ orbit.returned

/-- No positive shorter forward iteration returns to this same original base label. -/
theorem no_early_return (orbit : matching.Orbit base) (steps : Nat) (positive : 0 < steps)
    (small : steps < orbit.labels.length) : iterateForward matching steps base ≠ base :=
  orbit.minimal steps positive (orbit.nodes_length ▸ small)

/-- Read one same stored original orbit label at its retained bounded position. -/
@[expose] def get (orbit : matching.Orbit base) (index : Fin orbit.labels.length) : Fin count :=
  orbit.labels[index.val]'index.isLt

/-- Every original bounded orbit readback is the corresponding actual forward iterate from the same base. -/
theorem get_eq (orbit : matching.Orbit base) (index : Fin orbit.labels.length) :
    orbit.get index = iterateForward matching index.val base := orbit.node_eq (Fin.cast orbit.nodes_length index)

/-- The original first retained orbit label is its same original base label. -/
theorem first (orbit : matching.Orbit base) : orbit.get ⟨0, orbit.labels_positive⟩ = base := orbit.get_eq _

/-- The same retained orbit labels have their complete actual original iterate-table readback. -/
theorem labels_eq (orbit : matching.Orbit base) :
    orbit.labels = List.ofFn (fun index : Fin orbit.labels.length => iterateForward matching index.val base) :=
  (OfFn.Basic.ofFn_getElem orbit.labels).symm.trans (OfFn.Basic.ofFn_congr orbit.get_eq)

/-- Every original label occurs exactly once before the same orbit's first positive return. -/
theorem labels_nodup (orbit : matching.Orbit base) : orbit.labels.Nodup := orbit.nodes_unique

/-- The actual forward map takes every retained orbit label to its same stored cyclic successor. -/
theorem successor (orbit : matching.Orbit base) (index : Fin orbit.labels.length) :
    matching.forward (orbit.get index) = orbit.get (Successor.cyclicSuccessor orbit.labels_positive index) := by
  unfold Successor.cyclicSuccessor
  split
  · rename_i below
    rewrite [orbit.get_eq index, orbit.get_eq ⟨index.val + 1, below⟩]
    rfl
  · rename_i notBelow
    rewrite [orbit.get_eq index, orbit.get_eq ⟨0, orbit.labels_positive⟩]
    have last : index.val + 1 = orbit.labels.length := Nat.le_antisymm index.isLt (Nat.le_of_not_gt notBelow)
    exact (congrArg (fun steps => iterateForward matching steps base) last).trans orbit.returns

/-- Membership in the stored orbit retains an original bounded position and its exact label reading. -/
theorem mem_iff (orbit : matching.Orbit base) {label : Fin count} :
    label ∈ orbit.labels ↔ ∃ index, orbit.get index = label := by
  have stored : List.ofFn orbit.get = orbit.labels := OfFn.Basic.ofFn_getElem orbit.labels
  constructor
  · intro member
    exact OfFn.Basic.mem_ofFn.mp (stored.symm ▸ member)
  · intro member
    exact stored ▸ OfFn.Basic.mem_ofFn.mpr member

/-- Every bounded stored reading belongs to its same original orbit. -/
theorem get_mem (orbit : matching.Orbit base) (index : Fin orbit.labels.length) :
    orbit.get index ∈ orbit.labels := orbit.mem_iff.mpr ⟨index, rfl⟩

/-- The original starting label belongs to its own stored first-return orbit. -/
theorem base_mem (orbit : matching.Orbit base) : base ∈ orbit.labels :=
  Eq.mp (congrArg (fun label => label ∈ orbit.labels) orbit.first) (orbit.get_mem ⟨0, orbit.labels_positive⟩)

/-- Membership after finitely many original forward steps implies membership before those same steps.

Induction removes one actual forward step with the same orbit's backward
membership law. The original inverse equation preserves the earlier label
at each stage without constructing a replacement orbit.
-/
theorem mem_of_iterate_mem (orbit : matching.Orbit base) (steps : Nat) {label : Fin count}
    (member : iterateForward matching steps label ∈ orbit.labels) : label ∈ orbit.labels := by
  revert member
  induction steps with
  | zero => intro member; exact member
  | succ steps previous =>
      intro member
      have predecessor := orbit.backward_closed member
      change matching.backward (matching.forward (iterateForward matching steps label)) ∈ orbit.labels at predecessor
      exact previous (Eq.mp (congrArg (fun value : Fin count => value ∈ orbit.labels)
        (matching.backward_forward (iterateForward matching steps label))) predecessor)

/-- Every finite forward continuation of a stored orbit label remains in that same orbit. -/
theorem iterate_mem (orbit : matching.Orbit base) (steps : Nat) {label : Fin count}
    (member : label ∈ orbit.labels) : iterateForward matching steps label ∈ orbit.labels := by
  induction steps with
  | zero => exact member
  | succ steps ih => exact orbit.forward_closed ih

/-- Two stored return orbits sharing a label contain the first orbit's original base in the second orbit. -/
theorem base_mem_of_common {first last : Fin count} (left : matching.Orbit first) (right : matching.Orbit last)
    {label : Fin count} (inLeft : label ∈ left.labels) (inRight : label ∈ right.labels) :
    first ∈ right.labels := by
  obtain ⟨index, same⟩ := left.mem_iff.mp inLeft
  have returned : iterateForward matching (left.labels.length - index.val) label = first := by
    rewrite [← same, left.get_eq index]
    have split := Nat.Subtraction.add_sub_of_le (Nat.le_of_lt index.isLt)
    exact (iterateForward_add matching index.val (left.labels.length - index.val) first).symm.trans
      ((congrArg (fun steps => iterateForward matching steps first) split).trans left.returns)
  exact returned ▸ right.iterate_mem _ inRight

/-- A stored orbit whose base belongs to another stored orbit has all its labels in that original orbit. -/
theorem mem_of_base_mem {first last : Fin count} (left : matching.Orbit first) (right : matching.Orbit last)
    (baseMember : last ∈ left.labels) {label : Fin count} (member : label ∈ right.labels) :
    label ∈ left.labels := by
  obtain ⟨index, same⟩ := right.mem_iff.mp member
  have actual := (right.get_eq index).symm.trans same
  exact actual ▸ left.iterate_mem index.val baseMember

/-- Any positive actual return bounds the same original orbit's least return length. -/
theorem length_le_of_return (orbit : matching.Orbit base) (steps : Nat) (positive : 0 < steps)
    (returned : iterateForward matching steps base = base) : orbit.labels.length ≤ steps :=
  Nat.le_of_not_gt (fun small => orbit.no_early_return steps positive small returned)

/-- An original single-cycle certificate identifies the stored first return length with the original carrier size. -/
theorem length_eq_of_singleCycle (orbit : matching.Orbit base) (cycle : IsSingleCycle matching) :
    orbit.labels.length = count :=
  Nat.le_antisymm orbit.length_le
    (Nat.le_of_not_gt (fun small =>
      cycle.no_early_return base orbit.labels.length orbit.labels_positive small orbit.returns))

/-- Every original label belongs to a stored return orbit of a single-cycle bijection. -/
theorem contains_of_singleCycle (orbit : matching.Orbit base) (cycle : IsSingleCycle matching) (label : Fin count) :
    label ∈ orbit.labels := by
  obtain ⟨steps, reaches⟩ := cycle.reaches base label
  exact reaches ▸ orbit.iterate_mem steps.val orbit.base_mem

end Orbit

end Purelib.Data.Fin.Bijection
