module

import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
import Purelib.Data.List.Map
import Purelib.Data.List.Membership

/-!
# Original finite sparse coefficients

A coefficient is read from the original ordered finite term list. The
original canonical order and nonzero witnesses make these readings determine
the complete list. Equality can therefore be checked on the actual union of
the two finite supports, without evaluating an infinite variable carrier.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.List

section

variable {R : Type} [Zero R] {arity : Nat}

namespace Terms

/-- Read the coefficient of one original monomial from its retained finite ordered occurrences. -/
@[expose] def coefficient (index : Monomial arity) : List (Term R arity) → R
  | [] => 0
  | first :: remaining => if index = first.monomial then first.coefficient else coefficient index remaining

/-- The first original occurrence reads its same retained coefficient. -/
theorem coefficient_head (first : Term R arity) (remaining : List (Term R arity)) :
    coefficient first.monomial (first :: remaining) = first.coefficient := by
  rewrite [coefficient, ite_eq_left rfl]
  rfl

/-- Strict original monomial bounds exclude the indexed coefficient from the entire retained list. -/
theorem coefficient_zero_of_above (index : Monomial arity) (terms : List (Term R arity))
    (above : Above index terms) : coefficient index terms = 0 := by
  induction terms with
  | nil => rfl
  | cons first remaining ih =>
      have different : index ≠ first.monomial := by
        intro same
        exact Monomial.less_irrefl _ (same ▸ above.1)
      rewrite [coefficient, ite_eq_right different]
      exact ih above.2

/-- A monomial absent from every original occurrence has retained coefficient zero. -/
theorem coefficient_zero_of_absent (index : Monomial arity) (terms : List (Term R arity))
    (absent : ∀ term, term ∈ terms → index ≠ term.monomial) : coefficient index terms = 0 := by
  induction terms with
  | nil => rfl
  | cons first remaining ih =>
      rewrite [coefficient, ite_eq_right (absent first (List.mem_cons_self ..))]
      exact ih (fun term member => absent term (List.mem_cons_of_mem _ member))

/-- Original canonical lists with the same monomial coefficients have identical retained occurrences.

Strict order locates each first monomial in both lists. Its nonzero original
coefficient excludes a missing head; equal heads reduce the comparison to
the actual original tails. The proof uses no evaluation identity.
-/
theorem eq_of_coefficients (left right : List (Term R arity))
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (equal : ∀ index, coefficient index left = coefficient index right) : left = right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons first remaining =>
          have same := equal first.monomial
          rewrite [coefficient_head] at same
          exact (rightCanonical.1 same.symm).elim
  | cons first remaining ih =>
      cases right with
      | nil =>
          have same := equal first.monomial
          rewrite [coefficient_head] at same
          exact (leftCanonical.1 same).elim
      | cons second tail =>
          rcases Monomial.less_total first.monomial second.monomial with smaller | same | greater
          · have zero := coefficient_zero_of_above first.monomial (second :: tail)
              ⟨smaller, above_trans smaller rightCanonical.2.1⟩
            have same := equal first.monomial
            rewrite [coefficient_head, zero] at same
            exact (leftCanonical.1 same).elim
          · have coefficients := equal first.monomial
            rewrite [coefficient_head, same, coefficient_head] at coefficients
            have heads : first = second := by
              cases first
              cases second
              cases same
              cases coefficients
              rfl
            cases heads
            apply congrArg (List.cons first)
            apply ih tail leftCanonical.2.2 rightCanonical.2.2
            intro index
            by_cases same : index = first.monomial
            · cases same
              exact (coefficient_zero_of_above _ _ leftCanonical.2.1).trans
                (coefficient_zero_of_above _ _ rightCanonical.2.1).symm
            · have whole := equal index
              dsimp only [coefficient] at whole
              rewrite [ite_eq_right same, ite_eq_right same] at whole
              exact whole
          · have zero := coefficient_zero_of_above second.monomial (first :: remaining)
              ⟨greater, above_trans greater leftCanonical.2.1⟩
            have same := equal second.monomial
            rewrite [zero, coefficient_head] at same
            exact (rightCanonical.1 same.symm).elim

end Terms

namespace Sparse

/-- Read an original monomial coefficient from the same canonical finite term owner. -/
@[expose] def coefficient (polynomial : Sparse R arity) (index : Monomial arity) : R :=
  Terms.coefficient index polynomial.terms

/-- The actual finite support retains each original monomial occurrence in its original canonical order. -/
@[expose] def support (polynomial : Sparse R arity) : List (Monomial arity) :=
  polynomial.terms.map Term.monomial

/-- Equality of the retained coefficient readings identifies the complete original sparse polynomial. -/
theorem ext {left right : Sparse R arity}
    (equal : ∀ index, left.coefficient index = right.coefficient index) : left = right := by
  have terms := Terms.eq_of_coefficients left.terms right.terms left.canonical right.canonical equal
  cases left
  cases right
  cases terms
  rfl

/-- A monomial outside the actual original finite support reads coefficient zero. -/
theorem coefficient_zero_of_not_mem (polynomial : Sparse R arity) (index : Monomial arity)
    (absent : index ∉ polynomial.support) : polynomial.coefficient index = 0 := by
  apply Terms.coefficient_zero_of_absent
  intro term member same
  apply absent
  exact same ▸ Map.mem_map_of_mem (f := Term.monomial) member

/-- Equal readings on the actual union of two finite supports determine their original sparse polynomial owners. -/
theorem ext_support {left right : Sparse R arity}
    (equal : ∀ index, index ∈ left.support ∨ index ∈ right.support →
      left.coefficient index = right.coefficient index) : left = right := by
  apply ext
  intro index
  cases Membership.decideEq index left.support with
  | isTrue first => exact equal index (Or.inl first)
  | isFalse first =>
      cases Membership.decideEq index right.support with
      | isTrue second => exact equal index (Or.inr second)
      | isFalse second =>
          exact (left.coefficient_zero_of_not_mem index first).trans
            (right.coefficient_zero_of_not_mem index second).symm

end Sparse

end

section

variable {R : Type} [CommRing R] {arity : Nat}

namespace Terms

/-- On an original canonical list, coefficient lookup equals its finite indicator-weighted reading. -/
theorem coefficient_eq_weightedSum (index : Monomial arity) (terms : List (Term R arity))
    (canonical : Canonical terms) :
    coefficient index terms = weightedSum (fun monomial => if index = monomial then 1 else 0) terms := by
  induction terms with
  | nil => rfl
  | cons first remaining ih =>
      by_cases same : index = first.monomial
      · cases same
        rewrite [coefficient_head]
        change first.coefficient =
          first.coefficient * (if first.monomial = first.monomial then 1 else 0) + _
        rewrite [ite_eq_left rfl, mul_one, ← ih canonical.2.2,
          coefficient_zero_of_above _ _ canonical.2.1, add_zero]
        rfl
      · dsimp only [coefficient]
        rewrite [ite_eq_right same]
        change _ = first.coefficient * (if index = first.monomial then 1 else 0) + _
        rewrite [ite_eq_right same, mul_zero, zero_add]
        exact ih canonical.2.2

end Terms

namespace Sparse

/-- The finite coefficient reading is the same original coefficient-indicator weighted sum. -/
theorem coefficient_eq_weightedSum (polynomial : Sparse R arity) (index : Monomial arity) :
    polynomial.coefficient index =
      polynomial.weightedSum (fun monomial => if index = monomial then 1 else 0) :=
  Terms.coefficient_eq_weightedSum index polynomial.terms polynomial.canonical

/-- Equal original finite weighted readings determine the actual canonical coefficient owner.

Indicator weights recover each retained monomial coefficient. The original
finite canonical-list extensionality then identifies the whole polynomial;
no scalar evaluation-extensionality theorem is used.
-/
theorem ext_weightedSum {left right : Sparse R arity}
    (equal : ∀ weight, left.weightedSum weight = right.weightedSum weight) : left = right := by
  apply ext
  intro index
  rewrite [left.coefficient_eq_weightedSum, right.coefficient_eq_weightedSum]
  exact equal _

end Sparse

end

end Purelib.Polynomial.Multivariate
