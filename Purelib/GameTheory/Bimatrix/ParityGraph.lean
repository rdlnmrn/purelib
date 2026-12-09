module

import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega

/-! Paths and invariant preservation on finite undirected graphs of maximum degree two. -/

public section

namespace Purelib.GameTheory.Bimatrix

open Purelib.Data.List

set_option genInjectivity false in
/-- A displayed finite, simple, undirected graph of degree at most two. -/
structure ParityGraph (V : Type) where
  /-- A finite covering vertex list (not required to be duplicate-free). -/ vertices : List V
  /-- The list covers all vertices. -/ covers : ∀ v, v ∈ vertices
  /-- The complete ordered neighbors of each vertex. -/ neighbors : V → List V
  /-- Each vertex has degree at most two. -/ degree : ∀ v, (neighbors v).length ≤ 2
  /-- Parallel copies of a neighbor are excluded. -/ simple : ∀ v, (neighbors v).Nodup
  /-- No vertex is adjacent to itself. -/ loopless : ∀ v, v ∉ neighbors v
  /-- Each edge can be traversed in reverse. -/ symmetric : ∀ {u v}, u ∈ neighbors v → v ∈ neighbors u

namespace ParityGraph

variable {V : Type} [DecidableEq V] (G : ParityGraph V)

private def nextNeighbor (prev : V) : List V → Option V
  | a :: b :: _ => some (if a = prev then b else a)
  | _ => none

private theorem nextNeighbor_mem {prev next : V} : ∀ {ns : List V},
    nextNeighbor prev ns = some next → next ∈ ns
  | a :: b :: _, h => by
    have eq : (if a = prev then b else a) = next := Option.some.inj h
    rw [← eq]
    by_cases same : a = prev
    · rw [ite_eq_left same]; exact .tail _ (.head _)
    · rw [ite_eq_right same]; exact .head _

/-- Follow the edge different from the incoming edge, stopping at a leaf or the given bound. -/
def followPath (G : ParityGraph V) : Nat → V → V → V
  | 0, _, curr => curr
  | fuel + 1, prev, curr => match nextNeighbor prev (G.neighbors curr) with
    | none => curr
    | some next => G.followPath fuel curr next

private theorem followPath_succ (fuel : Nat) (prev curr : V) :
    G.followPath (fuel + 1) prev curr = match nextNeighbor prev (G.neighbors curr) with
    | none => curr
    | some next => G.followPath fuel curr next := (rfl)

/-- Any edge-preserved predicate holds at the terminal vertex of a path starting in it. -/
theorem followPath_preserves (G : ParityGraph V) {C : V → Prop}
    (closed : ∀ {u v}, v ∈ G.neighbors u → C u → C v) :
    ∀ (fuel : Nat) (prev curr : V), C curr → C (G.followPath fuel prev curr)
  | 0, _, _, hc => hc
  | fuel + 1, prev, curr, hc => by
    rw [followPath_succ]
    cases h : nextNeighbor prev (G.neighbors curr) with
    | none => exact hc
    | some next => exact G.followPath_preserves closed fuel curr next (closed (nextNeighbor_mem h) hc)

private theorem continuation {prev : V} {ns : List V} (edge : prev ∈ ns) (h : ns.Nodup) (bound : ns.length ≤ 2) :
    (nextNeighbor prev ns = none ∧ ns.length = 1) ∨
      ∃ next, nextNeighbor prev ns = some next ∧ next ≠ prev ∧ next ∈ ns ∧ ∀ w ∈ ns, w = prev ∨ w = next := by
  cases ns with
  | nil => exact nomatch edge
  | cons a ns =>
    cases ns with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons b rest =>
      cases rest with
      | cons c tail => change tail.length + 3 ≤ 2 at bound; omega0
      | nil =>
        have ab : a ≠ b := fun eq => (List.pairwise_cons.mp h).1 b (.head _) eq
        have pair (v : V) (hv : v ∈ [a, b]) : v = a ∨ v = b :=
          (Membership.mem_cons.mp hv).elim Or.inl (fun hb => .inr (Membership.mem_singleton.mp hb))
        rcases pair prev edge with eq | eq <;> subst prev
        · exact .inr ⟨b, congrArg some (ite_eq_left rfl), Ne.symm ab, .tail _ (.head _), pair⟩
        · exact .inr ⟨a, congrArg some (ite_eq_right ab), ab, .head _, fun w hw => (pair w hw).symm⟩

omit [DecidableEq V] in
private theorem nodup_length_le :
    ∀ {selected carrier : List V}, selected.Nodup →
      (∀ v ∈ selected, v ∈ carrier) → selected.length ≤ carrier.length
  | [], _, _, _ => Nat.zero_le _
  | head :: tail, carrier, distinct, contained => by
    rcases Membership.split_of_mem (contained head List.mem_cons_self) with ⟨before, after, split⟩
    have tailContained : ∀ v ∈ tail, v ∈ before ++ after := by
      intro v mem
      have inCarrier := contained v (List.mem_cons_of_mem head mem)
      rw [split] at inCarrier
      rcases Membership.mem_append.mp inCarrier with inBefore | inRest
      · exact Membership.mem_append.mpr (.inl inBefore)
      · cases inRest with
        | head => exact ((List.pairwise_cons.mp distinct).1 head mem rfl).elim
        | tail _ inAfter => exact Membership.mem_append.mpr (.inr inAfter)
    have bound := nodup_length_le (List.pairwise_cons.mp distinct).2 tailContained
    rw [Append.length_append] at bound
    rw [split, List.length_cons, Append.length_append, List.length_cons]
    omega0

private theorem walk {start : V} (fuel : Nat) (prev curr : V) (past : List V) (visited : start ∈ past)
    (fresh : curr ∉ past) (unique : past.Nodup) (back : prev ∈ G.neighbors curr)
    (previous : prev ∈ past)
    (sealedPast : ∀ v ∈ past, ∀ w ∈ G.neighbors v, w ∈ past ∨ (v = prev ∧ w = curr))
    (enough : G.vertices.length ≤ past.length + fuel) :
    G.followPath fuel prev curr ≠ start ∧ (G.neighbors (G.followPath fuel prev curr)).length = 1 := by
  induction fuel generalizing prev curr past with
  | zero =>
    have nd : (curr :: past).Nodup := .cons (fun v hv eq => fresh (eq.symm ▸ hv)) unique
    have bound := nodup_length_le nd (fun v _ => G.covers v)
    change past.length + 1 ≤ G.vertices.length at bound
    omega0
  | succ fuel ih =>
    rcases continuation back (G.simple curr) (G.degree curr) with ⟨leaf, deg⟩ | ⟨next, read, different, adj, only⟩
    · rw [followPath_succ, leaf]
      exact ⟨fun (eq : curr = start) => fresh (eq.symm ▸ visited), deg⟩
    · rw [followPath_succ, read]
      apply ih curr next (curr :: past) (.tail _ visited)
      · intro member
        rcases Membership.mem_cons.mp member with eq | old
        · exact G.loopless curr ((congrArg (fun v => v ∈ G.neighbors curr) eq).mp adj)
        · exact (sealedPast next old curr (G.symmetric adj)).elim fresh (fun pair => different pair.1)
      · exact .cons (fun v hv eq => fresh (eq.symm ▸ hv)) unique
      · exact G.symmetric adj
      · exact .head _
      · intro v hv w hw
        cases hv with
        | head =>
          rcases only w hw with eq | eq
          · exact .inl (.tail _ (eq.symm ▸ previous))
          · exact .inr ⟨rfl, eq⟩
        | tail _ old =>
          rcases sealedPast v old w hw with mem | ⟨_, eq⟩
          · exact .inl (.tail _ mem)
          · exact .inl (eq.symm ▸ List.Mem.head _)
      · change G.vertices.length ≤ (past.length + 1) + fuel; omega0

/-- Following the sole starting edge reaches a different degree-one vertex within the vertex count. -/
theorem parityPath_reaches_other_odd_vertex {start first : V} (initial : G.neighbors start = [first]) :
    let stop := G.followPath G.vertices.length start first
    stop ≠ start ∧ (G.neighbors stop).length = 1 := by
  have edge : first ∈ G.neighbors start := initial.symm ▸ List.Mem.head _
  have lift := fun (h : first = start) => (congrArg (· ∈ G.neighbors start) h).mp edge
  apply G.walk _ _ _ [start] (.head _) (fun h => G.loopless _ (lift (Membership.mem_singleton.mp h)))
    (.cons (fun _ h => nomatch h) .nil) (G.symmetric edge) (.head _)
  · intro v hv w hw
    have eq := Membership.mem_singleton.mp hv
    subst v
    exact .inr ⟨rfl, Membership.mem_singleton.mp (initial ▸ hw)⟩
  · change G.vertices.length ≤ 1 + G.vertices.length
    omega0

end ParityGraph

end Purelib.GameTheory.Bimatrix

end
