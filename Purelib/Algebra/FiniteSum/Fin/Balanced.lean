module

public import Purelib.Algebra.FiniteSum.Fin

/-! # Balanced ordered finite sums

Adjacent terms are combined before their sums are passed to the next round.
The retained equality is the original ordered finite sum. No term is dropped
or reordered, and the construction needs no commutativity to regroup terms.
-/

namespace Purelib.Algebra.FiniteSum.Fin

variable {K : Type u} [AddMonoid K]

/-- Combine consecutive pairs and retain the last term when it has no partner. -/
private def adjacentSums : List K → List K
  | [] => []
  | [last] => [last]
  | first :: second :: remaining => (first + second) :: adjacentSums remaining

/-- The original accumulating sum is unchanged by combining consecutive pairs. -/
private theorem adjacentSums_foldl : ∀ (terms : List K) (initial : K),
    (adjacentSums terms).foldl (· + ·) initial = terms.foldl (· + ·) initial
  | [], _ => rfl
  | [_], _ => rfl
  | first :: second :: remaining, initial => by
      change (adjacentSums remaining).foldl (· + ·) (initial + (first + second)) =
        remaining.foldl (· + ·) ((initial + first) + second)
      rw [← add_assoc]
      exact adjacentSums_foldl remaining ((initial + first) + second)

/-- Combine pairs until only one term remains, retaining a finite ordered fallback. -/
private def balance : Nat → List K → K
  | 0, terms => terms.foldl (· + ·) 0
  | _ + 1, [] => 0
  | _ + 1, [last] => last
  | rounds + 1, first :: second :: remaining => balance rounds (adjacentSums (first :: second :: remaining))

/-- Every finite balance budget gives the same original left-to-right sum. -/
private theorem balance_eq : ∀ rounds (terms : List K), balance rounds terms = terms.foldl (· + ·) 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [last] => (zero_add last).symm
  | rounds + 1, first :: second :: remaining =>
      (balance_eq rounds (adjacentSums (first :: second :: remaining))).trans
        (adjacentSums_foldl (first :: second :: remaining) 0)

/-- Sum a finite list of terms by balanced adjacent pairs. -/
public def sumListBalanced (terms : List K) : K :=
  balance terms.length terms

/-- The balanced list sum equals the original left-to-right fold. -/
public theorem sumListBalanced_eq (terms : List K) :
    sumListBalanced terms = terms.foldl (· + ·) 0 :=
  balance_eq terms.length terms

variable {R : Type v} [CommRing R]

/-- Sum the original finite table by balanced adjacent pairs.

Each round reduces a nontrivial list before the next round. The list length
provides the finite budget, and the original addition order is preserved
up to reassociation. This keeps early partial sums closer in size.
-/
public def sumFinBalanced {n : Nat} (values : Fin n → R) : R :=
  balance n (List.ofFn values)

/-- The balanced calculation equals the original ordered finite sum. -/
public theorem sumFinBalanced_eq {n : Nat} (values : Fin n → R) : sumFinBalanced values = sumFin values :=
  balance_eq n (List.ofFn values)

end Purelib.Algebra.FiniteSum.Fin
