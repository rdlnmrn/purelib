module

public import Purelib.Data.Fin.Check

/-! # Exact finite uniqueness checks on original indices -/

namespace Purelib.Data.Fin.Check

set_option genInjectivity false in
/-- Classify the satisfying indices of a finite predicate as empty, unique, or ambiguous. -/
public inductive Unique {size : Nat} (predicate : Fin size → Prop) where
  /-- Every original index fails the given predicate. -/
  | absent (missing : ∀ index, ¬ predicate index)
  /-- Exactly the indicated original index satisfies the given predicate. -/
  | one (index : Fin size) (holds : predicate index)
      (only : ∀ other, predicate other → other = index)
  /-- Two distinct original indices satisfy the given predicate. -/
  | many (first second : Fin size) (different : first ≠ second)
      (firstHolds : predicate first) (secondHolds : predicate second)

namespace Unique

/-- Inspect the bounded domain for its first two satisfying original indices.

The existing finite checker first searches for a witness, then excludes
that same original index while checking for any further witness.
-/
public def inspect {size : Nat} (predicate : Fin size → Prop) [DecidablePred predicate] :
    Unique predicate :=
  match Check.check (fun index => ¬ predicate index) with
  | .valid missing => .absent missing
  | .invalid first present =>
    if found : predicate first then
      match Check.check (fun index => index = first ∨ ¬ predicate index) with
      | .valid checked => .one first found fun other holds =>
        match checked other with
        | .inl same => same
        | .inr rejected => (rejected holds).elim
      | .invalid second other =>
        if next : predicate second then
          .many first second (fun equal => other (.inl equal.symm)) found next
        else (other (.inr next)).elim
    else (present found).elim

end Unique

set_option genInjectivity false in
/-- The original index's exact incidence in a finite feasible-pair relation. -/
public inductive Reciprocal {size targets : Nat} (feasible : Fin size → Fin targets → Prop)
    (index : Fin size) where
  /-- No opposite original index satisfies the relation. -/
  | unmatched (missing : ∀ other, ¬ feasible index other)
  /-- Two distinct opposite original indices satisfy this occurrence. -/
  | ambiguous (first second : Fin targets) (different : first ≠ second)
      (firstHolds : feasible index first) (secondHolds : feasible index second)
  /-- The two original indices satisfy the relation and are each other's unique matches. -/
  | paired (other : Fin targets) (holds : feasible index other)
      (targetOnly : ∀ target, feasible index target → target = other)
      (sourceOnly : ∀ source, feasible source other → source = index)
  /-- The unique opposite occurrence has two distinct feasible return incidences. -/
  | returnAmbiguous (other : Fin targets) (holds : feasible index other)
      (targetOnly : ∀ target, feasible index target → target = other)
      (first second : Fin size) (different : first ≠ second)
      (firstReturns : feasible first other) (secondReturns : feasible second other)

namespace Reciprocal

/-- Compose both original bounded lookups on the same exact feasible-pair relation.

An admitted forward pair always appears in its opposite search. When
that reverse search is unique, its actual original index must be the
one that began the forward search.
-/
public def resolve {size targets : Nat} {feasible : Fin size → Fin targets → Prop}
    (index : Fin size) (forward : Unique (feasible index))
    (reverse : (target : Fin targets) → Unique (fun source => feasible source target)) :
    Reciprocal feasible index :=
  match forward with
  | .absent missing => .unmatched missing
  | .many first second different left right => .ambiguous first second different left right
  | .one target holds only =>
    match reverse target with
    | .absent missing => (missing index holds).elim
    | .one _ _ sourceOnly =>
      .paired target holds only (fun next witness => (sourceOnly next witness).trans (sourceOnly index holds).symm)
    | .many first second different left right => .returnAmbiguous target holds only first second different left right

variable {size targets : Nat} {feasible : Fin size → Fin targets → Prop} {index : Fin size}

/-- Read the original opposite index exactly when this incidence is uniquely reciprocal. -/
public def mate : Reciprocal feasible index → Option (Fin targets)
  | .paired other _ _ _ => some other
  | _ => none

/-- A retained mate carries the original feasibility and both original uniqueness conditions. -/
public theorem mate_evidence (status : Reciprocal feasible index) (other : Fin targets)
    (read : status.mate = some other) :
    feasible index other ∧ (∀ target, feasible index target → target = other) ∧
      (∀ source, feasible source other → source = index) := by
  cases status with
  | unmatched _ => exact nomatch read
  | ambiguous => exact nomatch read
  | returnAmbiguous => exact nomatch read
  | paired target holds targetOnly sourceOnly =>
    have same : target = other := Option.some.inj read
    cases same
    exact ⟨holds, targetOnly, sourceOnly⟩

/-- Mutual uniqueness forces any exact inspection to select that same original pair. -/
public theorem mate_eq_of_mutual (status : Reciprocal feasible index) (other : Fin targets)
    (holds : feasible index other)
    (targetOnly : ∀ target, feasible index target → target = other)
    (sourceOnly : ∀ source, feasible source other → source = index) : status.mate = some other := by
  cases status with
  | unmatched missing => exact (missing other holds).elim
  | ambiguous first last different left right =>
    exact (different ((targetOnly first left).trans (targetOnly last right).symm)).elim
  | paired target found _ _ => exact congrArg some (targetOnly target found)
  | returnAmbiguous target found _ first last different left right =>
    have same := targetOnly target found
    cases same
    exact (different ((sourceOnly first left).trans (sourceOnly last right).symm)).elim

end Reciprocal

end Purelib.Data.Fin.Check
