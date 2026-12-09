module

import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega

/-! Termination of deterministic walks with distinct keys in a displayed finite list. -/

public section

namespace Purelib.Data.Function.TerminalIteration

open Purelib.Data.List

variable {State Key Answer : Type} (step : State → Sum Answer State) (key : State → Key)

/-- A prefix of successful advances, with the earlier keys recorded in reverse order.
The initial state and each actual step occur in the indices. -/
inductive Prefix (start : State) : List Key → State → Prop where
  /-- The walk starts with no previous keys. -/
  | start : Prefix start [] start
  /-- An actual advance adds exactly the departing state's key. -/
  | next {past current future} (before : Prefix start past current)
      (advance : step current = .inr future) : Prefix start (key current :: past) future

set_option genInjectivity false in
/-- A terminal answer with its originating state and a bound on the number of step calls. -/
structure Terminal (start : State) (limit : Nat) where
  /-- The state whose step returned the answer. -/ last : State
  /-- The answer read from the terminating step. -/ answer : Answer
  /-- The final step's exact outcome. -/ stopped : step last = .inl answer
  /-- The walk reaches this state using fewer than `limit` preceding advances. -/
  reached : ∃ past, Prefix step key start past last ∧ past.length < limit

variable {step key} {start : State}

private theorem nodup_length_le :
    ∀ {selected carrier : List Key}, selected.Nodup →
      (∀ k ∈ selected, k ∈ carrier) → selected.length ≤ carrier.length
  | [], _, _, _ => Nat.zero_le _
  | head :: tail, carrier, distinct, contained => by
    rcases Membership.split_of_mem (contained head List.mem_cons_self) with ⟨before, after, split⟩
    have tailContained : ∀ k ∈ tail, k ∈ before ++ after := by
      intro k mem
      have inCarrier := contained k (List.mem_cons_of_mem head mem)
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

private theorem past_mem {carrier : List Key}
    (covered : ∀ {past state}, Prefix step key start past state → key state ∈ carrier)
    {past : List Key} {state : State} (h : Prefix step key start past state) :
    ∀ k ∈ past, k ∈ carrier := by
  induction h with
  | start => intro _ member; exact nomatch member
  | next before _ ih =>
    intro k member
    cases member with
    | head => exact covered before
    | tail _ m => exact ih _ m

private theorem past_nodup
    (fresh : ∀ {past state}, Prefix step key start past state → key state ∉ past)
    {past : List Key} {state : State} (h : Prefix step key start past state) : past.Nodup := by
  induction h with
  | start => exact .nil
  | next before _ ih => exact .cons (fun _ mem eq => fresh before (eq ▸ mem)) ih

/-- Follow the given step until an answer is returned. The bound comes from the displayed key carrier.
Neither duplicate-freeness of `carrier` nor coverage of unreachable states is required: freshness on every
reached prefix excludes fuel exhaustion. -/
def run (step : State → Sum Answer State) (key : State → Key) (start : State)
    (carrier : List Key)
    (covered : ∀ {past state}, Prefix step key start past state → key state ∈ carrier)
    (fresh : ∀ {past state}, Prefix step key start past state → key state ∉ past) :
    Terminal step key start (carrier.length + 1) :=
  visit (carrier.length + 1) [] start .start (by change carrier.length < 0 + (carrier.length + 1); omega0)
where
  visit (fuel : Nat) (past : List Key) (state : State) (h : Prefix step key start past state)
      (enough : carrier.length < past.length + fuel) : Terminal step key start (carrier.length + 1) :=
    match fuel with
    | 0 => False.elim <| by
      have le := nodup_length_le (past_nodup fresh h) (past_mem covered h)
      omega0
    | fuel + 1 =>
      match eq : step state with
      | .inl value => ⟨state, value, eq, past, h,
          Nat.lt_succ_of_le (nodup_length_le (past_nodup fresh h) (past_mem covered h))⟩
      | .inr next => visit fuel (key state :: past) next (.next h eq) (by
          change carrier.length < past.length + 1 + fuel
          omega0)

end Purelib.Data.Function.TerminalIteration

end
