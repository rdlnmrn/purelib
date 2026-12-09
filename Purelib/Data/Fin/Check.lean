module

public import Purelib.Data.Fin
public import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity

section
public section

/-!
# Certified finite checks and selection

Universal checks retain either evidence at every original bounded index
or an actual failing occurrence. Typed selection retains the first complete
successful test payload or proves rejection at every original index.
-/

namespace Purelib.Data.Fin

set_option genInjectivity false in
/-- The certified result of checking a predicate on a finite index type.

A valid result carries a proof at every index. An invalid result retains a particular bounded index and a proof that the
predicate fails there. -/
inductive Check {size : Nat} (predicate : Fin size → Prop) where
  /-- The predicate holds at every bounded index. -/ | valid (checked : ∀ index, predicate index)
  /-- Retain a bounded index and a proof that its predicate fails. -/ | invalid (index : Fin size) (different : ¬
    predicate index)

constructive_injectivity Check

namespace Check

open Purelib.Data.Fin.Check in
/-- Decide a predicate at every bounded natural index and retain the evidence.

Using the supplied decidable predicate, inspect indices from zero upwards. Return either a proof that all indices
satisfy it or the first failing index with its refutation. -/
@[expose] def check : {size : Nat} → (predicate : Fin size → Prop) → [DecidablePred
  predicate] → Check predicate
  | 0, _, _ => .valid (fun index => Fin.elim0 index)
  | _ + 1, predicate, _ =>
      if head : predicate 0 then
        match Data.Fin.Check.check (fun index => predicate index.succ) with
        | .invalid index different => .invalid index.succ different
        | .valid tail => .valid (Purelib.Data.Fin.casesDependent head tail)
      else .invalid 0 head

/-- Decide a finite existential by checking its indices in order until a witness is found. -/
def decideExists : {size : Nat} → (predicate : Fin size → Prop) → [DecidablePred predicate] →
    Decidable (∃ index, predicate index)
  | 0, _, _ => .isFalse (fun ⟨index, _⟩ => Fin.elim0 index)
  | size + 1, predicate, decision =>
      match decision 0 with
      | .isTrue witness => .isTrue ⟨0, witness⟩
      | .isFalse noHead =>
          match @decideExists size (fun index => predicate index.succ) (fun index => decision index.succ) with
          | .isTrue tail => .isTrue (by
              obtain ⟨index, witness⟩ := tail
              exact ⟨index.succ, witness⟩)
          | .isFalse noTail => .isFalse (by
              intro ⟨index, witness⟩
              cases index using Purelib.Data.Fin.cases_induction with
              | first => exact noHead witness
              | following tail => exact noTail ⟨tail, witness⟩)

end Check

universe u

/-- Inspect original bounded indices for a retained successful payload or reject every original index.

The supplied test runs once at each visited index, from zero upwards.
Success returns that same complete payload immediately. If every test
rejects, the original head and tail certificates prove rejection at
every bounded index, without repeating a test or preparing another value.
-/
@[expose] def select : {size : Nat} → {Payload : Fin size → Type u} → {Rejected : Fin size → Prop} →
    ((index : Fin size) → PSum (Payload index) (Rejected index)) →
      PSum ((index : Fin size) × Payload index) (∀ index, Rejected index)
  | 0, _, _, _ => .inr (fun index => Fin.elim0 index)
  | _ + 1, _, _, test =>
      match test 0 with
      | .inl actual => .inl ⟨0, actual⟩
      | .inr headRejected =>
          match select (fun index => test index.succ) with
          | .inl ⟨index, actual⟩ => .inl ⟨index.succ, actual⟩
          | .inr tailRejected => .inr (casesDependent headRejected tailRejected)

/-- Collect one typed result per bounded index, returning the first failure when encountered. -/
def collect {Bad : Type} : {s : Nat} → (F : Fin s → Type) →
    ((j : Fin s) → Sum (F j) Bad) → Sum ((j : Fin s) → F j) Bad
  | 0, _, _ => .inl (fun i => nomatch i)
  | s + 1, F, f =>
    match f 0 with
    | .inr bad => .inr bad
    | .inl first =>
      match collect (s := s) (fun j => F j.succ) (fun j => f j.succ) with
      | .inr bad => .inr bad
      | .inl tail => .inl (_root_.Fin.cases first tail)

end Purelib.Data.Fin

end
