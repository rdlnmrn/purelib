module

public import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.List.Filter
public import Purelib.Data.List.Nodup
public import Purelib.Data.List.Membership
public import Purelib.Data.List.OfFn.Basic
public import Purelib.Data.List.OfFn.Nodup
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Exhaustive stored components of finite bijections

The first retained carrier entry supplies a cached first-return orbit. Removing
its actual stored nodes leaves a closed original subcollection. Structural fuel
recursion retains disjoint component lists and every original carrier index,
without quotienting or identifying equal projected observations.
-/

public section

namespace Purelib.Data.Fin.Bijection

open Purelib.Data.List

variable {count : Nat} {bijection : Bijection count count} {start : Fin count}

/-- Decide membership of original bounded indices by the owned structural equality scan. -/
private abbrev membershipDecidable (entry : Fin count) (values : List (Fin count)) : Decidable (entry ∈ values) :=
  @Membership.decideEq (Fin count) (instDecidableEqFin count) entry values

namespace Orbit

/-- Every original forward iterate remains in a supplied forward-closed original finite carrier. -/
private theorem iterate_mem_closed_carrier (bijection : Bijection count count) (carrier : List (Fin count))
    (closed : ∀ entry ∈ carrier, bijection.forward entry ∈ carrier) (start : Fin count) (member : start ∈ carrier)
    (steps : Nat) : iterateForward bijection steps start ∈ carrier := by
  induction steps with
  | zero => exact member
  | succ steps retained => exact closed _ retained

/-- Every retained orbit node belongs to a supplied closed original carrier containing its actual start. -/
theorem contained (orbit : Orbit bijection start) (carrier : List (Fin count))
    (closed : ∀ entry ∈ carrier, bijection.forward entry ∈ carrier) (member : start ∈ carrier)
    (entry : Fin count) (visited : entry ∈ orbit.nodes) : entry ∈ carrier := by
  rcases (orbit.mem_nodes entry).mp visited with ⟨index, located⟩
  have retained := iterate_mem_closed_carrier bijection carrier closed start member index.val
  rewrite [← orbit.node_eq index, located] at retained
  exact retained

/-- Remove the actual retained orbit nodes from a supplied original carrier, preserving every remaining occurrence. -/
@[expose] def remove (orbit : Orbit bijection start) (carrier : List (Fin count)) : List (Fin count) :=
  carrier.filter (fun entry =>
    !(@decide _ (@Membership.decideEq _ (instDecidableEqFin count) entry orbit.nodes)))

/-- Membership after removal retains its original carrier occurrence and absence from the same stored orbit. -/
theorem mem_remove (orbit : Orbit bijection start) (carrier : List (Fin count)) (entry : Fin count) :
    entry ∈ orbit.remove carrier ↔ entry ∈ carrier ∧ entry ∉ orbit.nodes := by
  constructor
  · intro member
    have selected := Filter.mem_filter.mp member
    refine ⟨selected.1, ?_⟩
    intro visited
    have accepted := @decide_eq_true _ (membershipDecidable entry orbit.nodes) visited
    rewrite [accepted] at selected
    cases selected.2
  · rintro ⟨member, unvisited⟩
    have rejected := @decide_eq_false _ (membershipDecidable entry orbit.nodes) unvisited
    exact Filter.mem_filter.mpr ⟨member, congrArg Bool.not rejected⟩

/-- Removing a stored orbit leaves a forward-closed subcollection of the same original finite carrier. -/
theorem remove_closed (orbit : Orbit bijection start) (carrier : List (Fin count))
    (closed : ∀ entry ∈ carrier, bijection.forward entry ∈ carrier) :
    ∀ entry ∈ orbit.remove carrier, bijection.forward entry ∈ orbit.remove carrier := by
  intro entry member
  have retained := (orbit.mem_remove carrier entry).mp member
  apply (orbit.mem_remove carrier (bijection.forward entry)).mpr
  refine ⟨closed entry retained.1, ?_⟩
  intro visited
  have previous := orbit.backward_closed visited
  rewrite [bijection.backward_forward] at previous
  exact retained.2 previous

/-- Removing the actual orbit of the displayed first entry strictly decreases the original carrier length. -/
theorem remove_head_length (orbit : Orbit bijection start) (tail : List (Fin count)) :
    (orbit.remove (start :: tail)).length ≤ tail.length := by
  unfold remove
  have accepted := @decide_eq_true _ (membershipDecidable start orbit.nodes) orbit.start_mem
  rewrite [Filter.filter_cons, accepted]
  change (tail.filter (fun entry => !(@decide _ (membershipDecidable entry orbit.nodes)))).length ≤ tail.length
  exact Filter.length_filter_le _ _

end Orbit

set_option genInjectivity false in
/-- One component retains its actual original start and cached first-return orbit. -/
structure Component (bijection : Bijection count count) where
  /-- The original starting index selected from the retained carrier order. -/
  start : Fin count
  /-- The same original start has its actual stored first-return orbit. -/
  orbit : Orbit bijection start

constructive_injectivity Component

namespace Component

/-- Adopt the same original start and supplied actual cached first-return orbit as one component. -/
@[expose] def ofOrbit (start : Fin count) (orbit : Orbit bijection start) : Component bijection := ⟨start, orbit⟩

/-- Read the actual original stored nodes of this retained component. -/
@[expose] def nodes (component : Component bijection) : List (Fin count) := component.orbit.nodes

end Component

set_option genInjectivity false in
/-- An original finite carrier is partitioned into actual retained bijection components.

Each component carries its original first-return certificate. Flattening the
stored component lists has no repeated original index and covers exactly the
same supplied carrier, including an explicit empty decomposition. -/
structure Decomposition (bijection : Bijection count count) (carrier : List (Fin count)) where
  /-- The actual stored components in deterministic original-carrier order. -/
  components : List (Component bijection)
  /-- Every original index occurs at most once across all stored components. -/
  unique : (components.flatMap Component.nodes).Nodup
  /-- The retained component lists contain exactly the original supplied carrier indices. -/
  covered : ∀ entry, entry ∈ components.flatMap Component.nodes ↔ entry ∈ carrier

constructive_injectivity Decomposition

namespace Decomposition

/-- Partition a duplicate-free forward-closed original carrier using its explicit finite length bound.

Each first-return orbit is computed once. Its stored nodes are used for removal,
and the same retained remainder is passed to the next structural fuel step. -/
@[expose] def ofClosedList (bijection : Bijection count count) :
    (fuel : Nat) → (carrier : List (Fin count)) → carrier.length ≤ fuel → carrier.Nodup →
    (∀ entry ∈ carrier, bijection.forward entry ∈ carrier) → Decomposition bijection carrier
  | 0, [], _, _, _ => ⟨[], .nil, fun _ => by
      constructor <;> intro impossible <;> nomatch impossible⟩
  | 0, _ :: tail, bound, _, _ => False.elim (Nat.not_succ_le_zero tail.length bound)
  | _ + 1, [], _, _, _ => ⟨[], .nil, fun _ => by
      constructor <;> intro impossible <;> nomatch impossible⟩
  | fuel + 1, first :: tail, bound, unique, closed =>
      let orbit := Orbit.ofPermutation bijection first
      let remaining := orbit.remove (first :: tail)
      let tailBound := Nat.le_of_succ_le_succ bound
      let rest := ofClosedList bijection fuel remaining
        (Nat.le_trans (orbit.remove_head_length tail) tailBound)
        (Nodup.filter _ unique) (orbit.remove_closed (first :: tail) closed)
      { components := Component.ofOrbit first orbit :: rest.components
        unique := Nodup.nodup_append orbit.nodes_unique rest.unique (by
          intro firstEntry visited lastEntry member same
          have absent := ((orbit.mem_remove (first :: tail) lastEntry).mp ((rest.covered lastEntry).mp member)).2
          exact absent (same ▸ visited))
        covered := fun entry => by
          change entry ∈ orbit.nodes ++ rest.components.flatMap Component.nodes ↔ entry ∈ first :: tail
          constructor
          · intro member
            rcases Membership.mem_append.mp member with visited | retained
            · exact orbit.contained (first :: tail) closed (List.Mem.head tail) entry visited
            · exact ((orbit.mem_remove (first :: tail) entry).mp ((rest.covered entry).mp retained)).1
          · intro member
            rcases @Decidable.em _ (membershipDecidable entry orbit.nodes) with visited | visited
            · exact Membership.mem_append.mpr (.inl visited)
            · exact Membership.mem_append.mpr (.inr ((rest.covered entry).mpr
                ((orbit.mem_remove (first :: tail) entry).mpr ⟨member, visited⟩))) }

/-- Construct exhaustive disjoint component cycles of the same original finite bijection.

The original bounded-index enumeration supplies the finite carrier once. Each
actual stored first-return orbit and retained remainder is reused throughout. -/
@[expose] def ofPermutation (bijection : Bijection count count) :
    Decomposition bijection (List.ofFn fun index : Fin count => index) :=
  let carrier := List.ofFn fun index : Fin count => index
  ofClosedList bijection count carrier (by rewrite [OfFn.Basic.length_ofFn]; exact Nat.le_refl count)
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
    (fun entry _ => OfFn.Basic.mem_ofFn.mpr ⟨bijection.forward entry, rfl⟩)

/-- Construct the same original permutation decomposition using a supplied exact carrier-count cache.

The equality transports only the original bounded carrier. The actual
supplied count and the same retained bijection feed the existing
first-return decomposition; no carrier size or permutation is rebuilt.
-/
def ofPermutationWithCount {carrierCount : Nat} (permutation : Bijection carrierCount carrierCount)
    (actualCount : Nat) (same : actualCount = carrierCount) :
    Decomposition permutation (List.ofFn fun index : Fin carrierCount => index) := by
  subst carrierCount
  exact ofPermutation permutation

/-- Every original finite index occurs in the retained exhaustive component-cycle lists. -/
theorem exhaustive (bijection : Bijection count count) (entry : Fin count) :
    entry ∈ (ofPermutation bijection).components.flatMap Component.nodes :=
  ((ofPermutation bijection).covered entry).mpr (OfFn.Basic.mem_ofFn.mpr ⟨entry, rfl⟩)

end Decomposition

end Purelib.Data.Fin.Bijection
