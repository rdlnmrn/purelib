module

import Init.Data.Nat.Basic

/-!
# Induction over bounded natural predecessors

For each supplied natural bound, ordinary successor induction constructs
evidence for exactly the smaller natural indices. The resulting induction
principle uses that evidence without a generic accessibility construction.
-/

namespace Purelib.Data.Nat.Induction

/-- Prove a natural-indexed proposition from all of its smaller cases.

For a given input, ordinary natural-number induction builds the predecessor
evidence up to that input. Each request retains an explicit strict bound, and
the supplied step constructs the next case from those bounded predecessors.
-/
@[elab_as_elim] public theorem strong {motive : Nat → Prop} (value : Nat)
    (step : ∀ current, (∀ previous, previous < current → motive previous) → motive current) :
    motive value := by
  have bounded : ∀ bound, ∀ previous, previous < bound → motive previous := by
    intro bound
    induction bound with
    | zero =>
        intro previous impossible
        exact False.elim (Nat.not_lt_zero previous impossible)
    | succ bound inductionHypothesis =>
        intro previous below
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ below) with
        | inl equal => exact equal.symm ▸ step bound inductionHypothesis
        | inr smaller => exact inductionHypothesis previous smaller
  exact step value (bounded value)

end Purelib.Data.Nat.Induction
