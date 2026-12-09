module

import Purelib.Data.List.Membership
public import Purelib.Polynomial.Multivariate.Monomial
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Canonical finite sparse polynomials

Each term retains a coefficient and an exponent vector in the original finite
variable order. Insertion combines equal monomials and removes zero coefficients;
every public polynomial carries the strict-order and nonzero-coefficient proof.
The executable operations do not require a completed polynomial ring or quotient.
-/

public section

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.List.Membership (mem_cons)

set_option genInjectivity false in
/-- One coefficient attached to a finite monomial in the original variable order. -/
structure Term (R : Type) (arity : Nat) where
  /-- The exponent vector of this occurrence. -/
  monomial : Monomial arity
  /-- The exact coefficient of this occurrence. -/
  coefficient : R
  deriving @[expose] DecidableEq

constructive_injectivity Term

namespace Terms

universe u

variable {R : Type} {arity : Nat}

/-- Every term is strictly above a displayed monomial in lexicographic order. -/
@[expose] def Above (lower : Monomial arity) : List (Term R arity) → Prop
  | [] => True
  | first :: remaining => Monomial.Less lower first.monomial ∧ Above lower remaining

/-- A finite term list has nonzero coefficients and strictly increasing monomials. -/
@[expose] def Canonical [Zero R] : List (Term R arity) → Prop
  | [] => True
  | first :: remaining => first.coefficient ≠ 0 ∧ Above first.monomial remaining ∧ Canonical remaining

/-- Insert one term, combining its coefficient with an existing equal monomial.

Zero input and combined coefficients are removed. The original suffix is
retained as soon as insertion or cancellation finishes. -/
@[expose] def insert [Zero R] [Add R] [DecidableEq R] (term : Term R arity) :
    List (Term R arity) → List (Term R arity)
  | [] => if term.coefficient = 0 then [] else [term]
  | first :: remaining =>
      if term.coefficient = 0 then first :: remaining
      else if Monomial.Less term.monomial first.monomial then term :: first :: remaining
      else if term.monomial = first.monomial then
        if term.coefficient + first.coefficient = 0 then remaining
        else ⟨first.monomial, term.coefficient + first.coefficient⟩ :: remaining
      else first :: insert term remaining

/-- Transitivity moves a lower bound past a smaller intermediate monomial. -/
theorem above_trans {lower middle : Monomial arity} {terms : List (Term R arity)}
    (smaller : Monomial.Less lower middle) (above : Above middle terms) : Above lower terms := by
  induction terms with
  | nil => exact True.intro
  | cons first remaining ih => exact ⟨Monomial.less_trans smaller above.1, ih above.2⟩

/-- Inserting a term above the bound preserves every retained term's lower bound. -/
theorem insert_above [Zero R] [Add R] [DecidableEq R] (lower : Monomial arity)
    (term : Term R arity) (terms : List (Term R arity))
    (termAbove : Monomial.Less lower term.monomial) (above : Above lower terms) :
    Above lower (insert term terms) := by
  induction terms with
  | nil =>
      unfold insert
      split
      · exact True.intro
      · exact ⟨termAbove, True.intro⟩
  | cons first remaining ih =>
      unfold insert
      split
      · exact above
      · split
        · exact ⟨termAbove, above⟩
        · split
          · split
            · exact above.2
            · exact ⟨above.1, above.2⟩
          · exact ⟨above.1, ih above.2⟩

/-- Canonical insertion preserves strict monomial order and nonzero coefficients. -/
theorem insert_canonical [Zero R] [Add R] [DecidableEq R] (term : Term R arity)
    (terms : List (Term R arity)) (canonical : Canonical terms) : Canonical (insert term terms) := by
  induction terms with
  | nil =>
      unfold insert
      split
      · exact True.intro
      · rename_i nonzero
        exact ⟨nonzero, True.intro, True.intro⟩
  | cons first remaining ih =>
      unfold insert
      split
      · exact canonical
      · rename_i nonzero
        split
        · rename_i smaller
          exact ⟨nonzero, ⟨smaller, above_trans smaller canonical.2.1⟩, canonical⟩
        · rename_i notSmaller
          split
          · split
            · exact canonical.2.2
            · rename_i combinedNonzero
              exact ⟨combinedNonzero, canonical.2.1, canonical.2.2⟩
          · rename_i different
            have greater := Monomial.less_of_not_less_of_ne notSmaller different
            exact ⟨canonical.1, insert_above first.monomial term remaining greater canonical.2.1,
              ih canonical.2.2⟩

/-- Accumulate a finite list into an existing term list using canonical insertion. -/
@[expose] def accumulate [Zero R] [Add R] [DecidableEq R] :
    List (Term R arity) → List (Term R arity) → List (Term R arity)
  | [], result => result
  | first :: remaining, result => accumulate remaining (insert first result)

/-- Accumulation preserves a canonical accumulator even when its inputs are unordered. -/
theorem accumulate_canonical [Zero R] [Add R] [DecidableEq R]
    (input result : List (Term R arity)) (canonical : Canonical result) :
    Canonical (accumulate input result) := by
  induction input generalizing result with
  | nil => exact canonical
  | cons first remaining ih => exact ih _ (insert_canonical first result canonical)

/-- Multiply one term by every retained term and canonically insert the products. -/
@[expose] def multiplyTerm [Zero R] [Add R] [Mul R] [DecidableEq R] (term : Term R arity) :
    List (Term R arity) → List (Term R arity) → List (Term R arity)
  | [], result => result
  | first :: remaining, result =>
      multiplyTerm term remaining
        (insert ⟨Monomial.add term.monomial first.monomial, term.coefficient * first.coefficient⟩ result)

/-- Term multiplication preserves a canonical accumulator. -/
theorem multiplyTerm_canonical [Zero R] [Add R] [Mul R] [DecidableEq R]
    (term : Term R arity) (input result : List (Term R arity)) (canonical : Canonical result) :
    Canonical (multiplyTerm term input result) := by
  induction input generalizing result with
  | nil => exact canonical
  | cons first remaining ih => exact ih _ (insert_canonical _ result canonical)

/-- Accumulate the complete finite convolution of two term lists. -/
@[expose] def multiply [Zero R] [Add R] [Mul R] [DecidableEq R] :
    List (Term R arity) → List (Term R arity) → List (Term R arity) → List (Term R arity)
  | [], _, result => result
  | first :: remaining, right, result => multiply remaining right (multiplyTerm first right result)

/-- Finite convolution preserves a canonical accumulator. -/
theorem multiply_canonical [Zero R] [Add R] [Mul R] [DecidableEq R]
    (left right result : List (Term R arity)) (canonical : Canonical result) :
    Canonical (multiply left right result) := by
  induction left generalizing result with
  | nil => exact canonical
  | cons first remaining ih => exact ih _ (multiplyTerm_canonical first right result canonical)

/-- Every retained monomial satisfies the supplied scalar exponent-vector property. -/
@[expose] def MonomialsSatisfy (property : Monomial arity → Prop) : List (Term R arity) → Prop
  | [] => True
  | first :: remaining => property first.monomial ∧ MonomialsSatisfy property remaining

/-- Transport a finite monomial property through a pointwise implication. -/
theorem monomialsSatisfy_mono {first last : Monomial arity → Prop}
    (implies : ∀ monomial, first monomial → last monomial) :
    (terms : List (Term R arity)) → MonomialsSatisfy first terms → MonomialsSatisfy last terms
  | [], _ => True.intro
  | head :: tail, holds => ⟨implies head.monomial holds.1, monomialsSatisfy_mono implies tail holds.2⟩

/-- Read a monomial property at an actual occurrence in the retained finite list. -/
theorem monomialsSatisfy_of_mem (property : Monomial arity → Prop) :
    (terms : List (Term R arity)) → MonomialsSatisfy property terms →
    (term : Term R arity) → term ∈ terms → property term.monomial
  | [], _, _, present => by cases present
  | first :: remaining, holds, term, present => by
      cases mem_cons.mp present with
      | inl same => cases same; exact holds.1
      | inr later => exact monomialsSatisfy_of_mem property remaining holds.2 term later

/-- Properties at every actual retained occurrence supply the corresponding finite monomial predicate. -/
theorem monomialsSatisfy_of_forall_mem (property : Monomial arity → Prop) :
    (terms : List (Term R arity)) → (∀ term, term ∈ terms → property term.monomial) →
    MonomialsSatisfy property terms
  | [], _ => True.intro
  | first :: remaining, holds =>
      ⟨holds first (mem_cons.mpr (Or.inl rfl)),
        monomialsSatisfy_of_forall_mem property remaining
          (fun term present => holds term (mem_cons.mpr (Or.inr present)))⟩

/-- Canonical insertion preserves properties of the input and every original output monomial.

Combining equal monomials changes only their coefficient. Cancellation removes
an occurrence; no branch introduces a new exponent vector.
-/
theorem insert_monomialsSatisfy [Zero R] [Add R] [DecidableEq R]
    (property : Monomial arity → Prop) (term : Term R arity) (terms : List (Term R arity))
    (head : property term.monomial) (tail : MonomialsSatisfy property terms) :
    MonomialsSatisfy property (insert term terms) := by
  induction terms with
  | nil =>
      unfold insert
      split
      · exact True.intro
      · exact ⟨head, True.intro⟩
  | cons first remaining ih =>
      unfold insert
      split
      · exact tail
      · split
        · exact ⟨head, tail⟩
        · split
          · split
            · exact tail.2
            · exact tail
          · exact ⟨tail.1, ih tail.2⟩

/-- Canonical accumulation preserves a common property of both actual finite input lists. -/
theorem accumulate_monomialsSatisfy [Zero R] [Add R] [DecidableEq R]
    (property : Monomial arity → Prop) (input result : List (Term R arity))
    (head : MonomialsSatisfy property input) (tail : MonomialsSatisfy property result) :
    MonomialsSatisfy property (accumulate input result) := by
  induction input generalizing result with
  | nil => exact tail
  | cons first remaining ih =>
      exact ih _ head.2 (insert_monomialsSatisfy property first result head.1 tail)

/-- A retained monomial property survives multiplication by one term and canonical insertion. -/
theorem multiplyTerm_monomialsSatisfy [Zero R] [Add R] [Mul R] [DecidableEq R]
    (property : Monomial arity → Prop) (term : Term R arity) (input result : List (Term R arity))
    (products : MonomialsSatisfy (fun monomial => property (Monomial.add term.monomial monomial)) input)
    (retained : MonomialsSatisfy property result) :
    MonomialsSatisfy property (multiplyTerm term input result) := by
  induction input generalizing result with
  | nil => exact retained
  | cons first remaining ih =>
      exact ih _ products.2 (insert_monomialsSatisfy property _ result products.1 retained)

/-- Every surviving canonical convolution monomial satisfies the supplied property of each actual product. -/
theorem multiply_monomialsSatisfy [Zero R] [Add R] [Mul R] [DecidableEq R]
    (property : Monomial arity → Prop) (left right result : List (Term R arity))
    (products : MonomialsSatisfy
      (fun first => MonomialsSatisfy (fun second => property (Monomial.add first second)) right) left)
    (retained : MonomialsSatisfy property result) :
    MonomialsSatisfy property (multiply left right result) := by
  induction left generalizing result with
  | nil => exact retained
  | cons first remaining ih =>
      exact ih _ products.2 (multiplyTerm_monomialsSatisfy property first right result products.1 retained)

/-- Inserting any term strictly above the head leaves the head unchanged and recurses into the tail. -/
private theorem insert_of_above [Zero R] [Add R] [DecidableEq R]
    (head term : Term R arity) (tail : List (Term R arity))
    (smaller : Monomial.Less head.monomial term.monomial) :
    insert term (head :: tail) = head :: insert term tail := by
  change (if term.coefficient = 0 then head :: tail
    else if Monomial.Less term.monomial head.monomial then term :: head :: tail
    else if term.monomial = head.monomial then
      if term.coefficient + head.coefficient = 0 then tail
      else ⟨head.monomial, term.coefficient + head.coefficient⟩ :: tail
    else head :: insert term tail) = head :: insert term tail
  split
  · rename_i zero
    cases tail with
    | nil => unfold insert; rw [ite_eq_left zero]
    | cons next rest => unfold insert; rw [ite_eq_left zero]
  · have notLess : ¬ Monomial.Less term.monomial head.monomial := Monomial.not_less_reverse smaller
    have neq : term.monomial ≠ head.monomial := fun h => Monomial.less_irrefl head.monomial (h ▸ smaller)
    rw [ite_eq_right notLess, ite_eq_right neq]

/-- Accumulating terms strictly above a canonical head preserves that head at the front. -/
private theorem accumulate_cons_of_above [Zero R] [Add R] [DecidableEq R]
    (head : Term R arity) (input tail : List (Term R arity))
    (above : Above head.monomial input) :
    accumulate input (head :: tail) = head :: accumulate input tail := by
  induction input generalizing tail with
  | nil => rfl
  | cons first remaining ih =>
      change accumulate remaining (insert first (head :: tail)) = head :: accumulate remaining (insert first tail)
      rw [insert_of_above head first tail above.1]
      exact ih (insert first tail) above.2

/-- Linearly merge two canonical term lists with an explicit structural fuel bound. -/
@[expose] def mergeFuel [Zero R] [Add R] [DecidableEq R] :
    Nat → List (Term R arity) → List (Term R arity) → List (Term R arity)
  | _, [], right => right
  | _, left, [] => left
  | 0, left, right => accumulate left right
  | fuel + 1, first :: leftTail, second :: rightTail =>
      if Monomial.Less first.monomial second.monomial then
        first :: mergeFuel fuel leftTail (second :: rightTail)
      else if first.monomial = second.monomial then
        let combined := first.coefficient + second.coefficient
        if combined = 0 then mergeFuel fuel leftTail rightTail
        else ⟨second.monomial, combined⟩ :: mergeFuel fuel leftTail rightTail
      else
        second :: mergeFuel fuel (first :: leftTail) rightTail

/-- Linearly merge two canonical term lists in strictly increasing monomial order. -/
@[expose] def merge [Zero R] [Add R] [DecidableEq R]
    (left right : List (Term R arity)) : List (Term R arity) :=
  match left, right with
  | [], right => right
  | left, [] => left
  | [first], second :: rightTail => insert first (second :: rightTail)
  | first :: next :: leftTail, second :: rightTail =>
      mergeFuel ((first :: next :: leftTail).length + (second :: rightTail).length)
        (first :: next :: leftTail) (second :: rightTail)

/-- For canonical inputs, linear merge produces the exact same term list as canonical accumulation. -/
theorem mergeFuel_eq_accumulate [Zero R] [Add R] [DecidableEq R]
    (fuel : Nat) (left right : List (Term R arity))
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    mergeFuel fuel left right = accumulate left right := by
  have accumulateNil : ∀ (xs : List (Term R arity)), Canonical xs → accumulate xs [] = xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x rest ihr =>
        change accumulate rest (insert x []) = x :: rest
        unfold insert
        rw [ite_eq_right hxs.1, accumulate_cons_of_above x rest [] hxs.2.1, ihr hxs.2.2]
  induction fuel generalizing left right with
  | zero =>
      cases left with
      | nil => rfl
      | cons first leftTail =>
          cases right with
          | nil => exact (accumulateNil (first :: leftTail) leftCanonical).symm
          | cons second rightTail => rfl
  | succ fuel ih =>
      cases left with
      | nil => rfl
      | cons first leftTail =>
          cases right with
          | nil => exact (accumulateNil (first :: leftTail) leftCanonical).symm
          | cons second rightTail =>
              dsimp only [mergeFuel]
              change (if Monomial.Less first.monomial second.monomial then
                first :: mergeFuel fuel leftTail (second :: rightTail)
              else if first.monomial = second.monomial then
                let combined := first.coefficient + second.coefficient
                if combined = 0 then mergeFuel fuel leftTail rightTail
                else ⟨second.monomial, combined⟩ :: mergeFuel fuel leftTail rightTail
              else
                second :: mergeFuel fuel (first :: leftTail) rightTail) =
                accumulate leftTail (insert first (second :: rightTail))
              split
              · rename_i smaller
                unfold insert
                rw [ite_eq_right leftCanonical.1, ite_eq_left smaller,
                  accumulate_cons_of_above first leftTail (second :: rightTail) leftCanonical.2.1,
                  ih leftTail (second :: rightTail) leftCanonical.2.2 rightCanonical]
              · rename_i notSmaller
                split
                · rename_i same
                  unfold insert
                  rw [ite_eq_right leftCanonical.1, ite_eq_right notSmaller, ite_eq_left same]
                  have aboveLeft : Above second.monomial leftTail := same ▸ leftCanonical.2.1
                  split
                  · rename_i cancel
                    rw [ite_eq_left cancel]
                    exact ih leftTail rightTail leftCanonical.2.2 rightCanonical.2.2
                  · rename_i keep
                    rw [ite_eq_right keep,
                      accumulate_cons_of_above ⟨second.monomial, first.coefficient + second.coefficient⟩
                        leftTail rightTail aboveLeft,
                      ih leftTail rightTail leftCanonical.2.2 rightCanonical.2.2]
                · rename_i different
                  have greater := Monomial.less_of_not_less_of_ne notSmaller different
                  rw [insert_of_above second first rightTail greater,
                    accumulate_cons_of_above second leftTail (insert first rightTail)
                      (above_trans greater leftCanonical.2.1)]
                  exact congrArg (second :: ·)
                    (ih (first :: leftTail) rightTail leftCanonical rightCanonical.2.2)

/-- Linearly merging two canonical term lists equals accumulating the left list into the right. -/
theorem merge_eq_accumulate [Zero R] [Add R] [DecidableEq R]
    {left right : List (Term R arity)} (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    merge left right = accumulate left right := by
  cases left with
  | nil => exact mergeFuel_eq_accumulate 0 [] right leftCanonical rightCanonical
  | cons first leftTail =>
      cases right with
      | nil => exact mergeFuel_eq_accumulate 0 (first :: leftTail) [] leftCanonical rightCanonical
      | cons second rightTail =>
          cases leftTail with
          | nil => rfl
          | cons next rest =>
              exact mergeFuel_eq_accumulate _ _ _ leftCanonical rightCanonical

/-- Linearly merging two canonical term lists preserves canonical order and nonzero coefficients. -/
theorem merge_canonical [Zero R] [Add R] [DecidableEq R]
    {left right : List (Term R arity)} (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    Canonical (merge left right) := by
  rw [merge_eq_accumulate leftCanonical rightCanonical]
  exact accumulate_canonical left right rightCanonical

/-- Linearly merging two canonical term lists preserves a common monomial predicate. -/
theorem merge_monomialsSatisfy [Zero R] [Add R] [DecidableEq R]
    (property : Monomial arity → Prop) {left right : List (Term R arity)}
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (head : MonomialsSatisfy property left) (tail : MonomialsSatisfy property right) :
    MonomialsSatisfy property (merge left right) := by
  rw [merge_eq_accumulate leftCanonical rightCanonical]
  exact accumulate_monomialsSatisfy property left right head tail

/-- Multiply every term in a canonical list by one term in linear time, dropping zero products. -/
@[expose] def scaleShift [Zero R] [Mul R] [DecidableEq R] (term : Term R arity) :
    List (Term R arity) → List (Term R arity)
  | [] => []
  | first :: remaining =>
      let coeff := term.coefficient * first.coefficient
      if coeff = 0 then scaleShift term remaining
      else ⟨Monomial.add term.monomial first.monomial, coeff⟩ :: scaleShift term remaining

/-- Shifting and scaling a term list above a lower bound stays above the shifted lower bound. -/
private theorem scaleShift_above [Zero R] [Mul R] [DecidableEq R]
    (term : Term R arity) (lower : Monomial arity) (terms : List (Term R arity))
    (above : Above lower terms) :
    Above (Monomial.add term.monomial lower) (scaleShift term terms) := by
  induction terms with
  | nil => exact True.intro
  | cons first remaining ih =>
      unfold scaleShift
      dsimp only
      split
      · exact ih above.2
      · exact ⟨Monomial.add_less_right term.monomial above.1, ih above.2⟩

/-- Shifting and scaling a canonical term list preserves strict monomial order and nonzero coefficients. -/
theorem scaleShift_canonical [Zero R] [Mul R] [DecidableEq R]
    (term : Term R arity) (terms : List (Term R arity)) (canonical : Canonical terms) :
    Canonical (scaleShift term terms) := by
  induction terms with
  | nil => exact True.intro
  | cons first remaining ih =>
      unfold scaleShift
      dsimp only
      split
      · exact ih canonical.2.2
      · rename_i nonzero
        exact ⟨nonzero, scaleShift_above term first.monomial remaining canonical.2.1, ih canonical.2.2⟩

/-- Shifting and scaling preserves any monomial predicate satisfied by each shifted monomial. -/
theorem scaleShift_monomialsSatisfy [Zero R] [Mul R] [DecidableEq R]
    (property : Monomial arity → Prop) (term : Term R arity) (terms : List (Term R arity))
    (products : MonomialsSatisfy (fun monomial => property (Monomial.add term.monomial monomial)) terms) :
    MonomialsSatisfy property (scaleShift term terms) := by
  induction terms with
  | nil => exact True.intro
  | cons first remaining ih =>
      unfold scaleShift
      dsimp only
      split
      · exact ih products.2
      · exact ⟨products.1, ih products.2⟩

/-- Every row in a finite list of term lists is canonical. -/
@[expose] def AllCanonical [Zero R] : List (List (Term R arity)) → Prop
  | [] => True
  | first :: remaining => Canonical first ∧ AllCanonical remaining

/-- Every row in a finite list of term lists satisfies the supplied monomial predicate. -/
@[expose] def AllMonomialsSatisfy (property : Monomial arity → Prop) : List (List (Term R arity)) → Prop
  | [] => True
  | first :: remaining => MonomialsSatisfy property first ∧ AllMonomialsSatisfy property remaining

/-- Pairwise merge adjacent canonical rows in one pass. -/
@[expose] def mergePairs [Zero R] [Add R] [DecidableEq R] :
    List (List (Term R arity)) → List (List (Term R arity))
  | [] => []
  | [single] => [single]
  | first :: second :: remaining => merge first second :: mergePairs remaining

/-- Pairwise merging preserves canonicity of every retained row. -/
theorem mergePairs_canonical [Zero R] [Add R] [DecidableEq R] :
    (rows : List (List (Term R arity))) → AllCanonical rows → AllCanonical (mergePairs rows)
  | [], _ => True.intro
  | [_], h => h
  | _ :: _ :: remaining, h => ⟨merge_canonical h.1 h.2.1, mergePairs_canonical remaining h.2.2⟩

/-- Pairwise merging preserves a common monomial predicate across canonical rows. -/
theorem mergePairs_monomialsSatisfy [Zero R] [Add R] [DecidableEq R]
    (property : Monomial arity → Prop) :
    (rows : List (List (Term R arity))) → AllCanonical rows → AllMonomialsSatisfy property rows →
    AllMonomialsSatisfy property (mergePairs rows)
  | [], _, _ => True.intro
  | [_], _, h => h
  | _ :: _ :: remaining, hc, hp =>
      ⟨merge_monomialsSatisfy property hc.1 hc.2.1 hp.1 hp.2.1,
        mergePairs_monomialsSatisfy property remaining hc.2.2 hp.2.2⟩

/-- Linearly merge a finite list of canonical rows by structural recursion. -/
@[expose] def mergeRowsLinear [Zero R] [Add R] [DecidableEq R] :
    List (List (Term R arity)) → List (Term R arity)
  | [] => []
  | [single] => single
  | first :: remaining => merge first (mergeRowsLinear remaining)

/-- Linear row merging preserves canonicity. -/
private theorem mergeRowsLinear_canonical [Zero R] [Add R] [DecidableEq R] :
    (rows : List (List (Term R arity))) → AllCanonical rows → Canonical (mergeRowsLinear rows)
  | [], _ => True.intro
  | [_], h => h.1
  | _ :: second :: tail, h => merge_canonical h.1 (mergeRowsLinear_canonical (second :: tail) h.2)

/-- Linear row merging preserves a common monomial predicate on canonical rows. -/
private theorem mergeRowsLinear_monomialsSatisfy [Zero R] [Add R] [DecidableEq R]
    (property : Monomial arity → Prop) :
    (rows : List (List (Term R arity))) → AllCanonical rows → AllMonomialsSatisfy property rows →
    MonomialsSatisfy property (mergeRowsLinear rows)
  | [], _, _ => True.intro
  | [_], _, h => h.1
  | _ :: second :: tail, hc, hp =>
      merge_monomialsSatisfy property hc.1 (mergeRowsLinear_canonical (second :: tail) hc.2)
        hp.1 (mergeRowsLinear_monomialsSatisfy property (second :: tail) hc.2 hp.2)

/-- Repeatedly pairwise-merge canonical rows with an explicit structural fuel bound. -/
@[expose] def mergeRowsFuel [Zero R] [Add R] [DecidableEq R] :
    Nat → List (List (Term R arity)) → List (Term R arity)
  | 0, rows => mergeRowsLinear rows
  | fuel + 1, rows =>
      match rows with
      | [] => []
      | [single] => single
      | _ => mergeRowsFuel fuel (mergePairs rows)

/-- Balanced row merging preserves canonicity. -/
theorem mergeRowsFuel_canonical [Zero R] [Add R] [DecidableEq R]
    (fuel : Nat) (rows : List (List (Term R arity))) (canonical : AllCanonical rows) :
    Canonical (mergeRowsFuel fuel rows) := by
  induction fuel generalizing rows with
  | zero => exact mergeRowsLinear_canonical rows canonical
  | succ fuel ih =>
      cases rows with
      | nil => exact True.intro
      | cons first remaining =>
          cases remaining with
          | nil => exact canonical.1
          | cons second tail =>
              exact ih (mergePairs (first :: second :: tail)) (mergePairs_canonical _ canonical)

/-- Balanced row merging preserves a common monomial predicate on canonical rows. -/
theorem mergeRowsFuel_monomialsSatisfy [Zero R] [Add R] [DecidableEq R]
    (property : Monomial arity → Prop) (fuel : Nat) (rows : List (List (Term R arity)))
    (canonical : AllCanonical rows) (holds : AllMonomialsSatisfy property rows) :
    MonomialsSatisfy property (mergeRowsFuel fuel rows) := by
  induction fuel generalizing rows with
  | zero => exact mergeRowsLinear_monomialsSatisfy property rows canonical holds
  | succ fuel ih =>
      cases rows with
      | nil => exact True.intro
      | cons first remaining =>
          cases remaining with
          | nil => exact holds.1
          | cons second tail =>
              exact ih (mergePairs (first :: second :: tail))
                (mergePairs_canonical _ canonical)
                (mergePairs_monomialsSatisfy property _ canonical holds)

/-- Build the shifted canonical product rows for every term in the left list. -/
@[expose] def scaleShiftRows [Zero R] [Mul R] [DecidableEq R]
    (left right : List (Term R arity)) : List (List (Term R arity)) :=
  left.map fun term => scaleShift term right

/-- Every shifted product row is canonical when the right list is canonical. -/
theorem scaleShiftRows_canonical [Zero R] [Mul R] [DecidableEq R]
    (left right : List (Term R arity)) (rightCanonical : Canonical right) :
    AllCanonical (scaleShiftRows left right) := by
  induction left with
  | nil => exact True.intro
  | cons first remaining ih => exact ⟨scaleShift_canonical first right rightCanonical, ih⟩

/-- Every shifted product row satisfies a monomial predicate satisfied by all pairwise sums. -/
theorem scaleShiftRows_monomialsSatisfy [Zero R] [Mul R] [DecidableEq R]
    (property : Monomial arity → Prop) (left right : List (Term R arity))
    (products : MonomialsSatisfy
      (fun first => MonomialsSatisfy (fun second => property (Monomial.add first second)) right) left) :
    AllMonomialsSatisfy property (scaleShiftRows left right) := by
  induction left with
  | nil => exact True.intro
  | cons first remaining ih =>
      exact ⟨scaleShift_monomialsSatisfy property first right products.1, ih products.2⟩

/-- Compute the canonical convolution of two canonical term lists by balanced pairwise row merging. -/
@[expose] def multiplyBalanced [Zero R] [Add R] [Mul R] [DecidableEq R]
    (left right : List (Term R arity)) : List (Term R arity) :=
  match left, right with
  | [], _ => []
  | _, [] => []
  | [single], rightHead :: rightTail => scaleShift single (rightHead :: rightTail)
  | first :: second :: rest, rightHead :: rightTail =>
      mergeRowsFuel (first :: second :: rest).length
        (scaleShiftRows (first :: second :: rest) (rightHead :: rightTail))

/-- On a nonempty right factor, the guarded branches agree with balanced row merging. -/
private theorem multiplyBalanced_cons_eq_mergeRowsFuel [Zero R] [Add R] [Mul R] [DecidableEq R]
    (left : List (Term R arity)) (rightHead : Term R arity) (rightTail : List (Term R arity)) :
    multiplyBalanced left (rightHead :: rightTail) =
      mergeRowsFuel left.length (scaleShiftRows left (rightHead :: rightTail)) := by
  cases left with
  | nil => rfl
  | cons first remaining =>
      cases remaining with
      | nil => rfl
      | cons _ _ => rfl

/-- Balanced convolution preserves canonicity when the right term list is canonical. -/
theorem multiplyBalanced_canonical [Zero R] [Add R] [Mul R] [DecidableEq R]
    (left right : List (Term R arity)) (rightCanonical : Canonical right) :
    Canonical (multiplyBalanced left right) := by
  cases right with
  | nil => cases left <;> exact True.intro
  | cons rightHead rightTail =>
      rw [multiplyBalanced_cons_eq_mergeRowsFuel]
      exact mergeRowsFuel_canonical left.length _ (scaleShiftRows_canonical left _ rightCanonical)

/-- Balanced convolution preserves a common monomial predicate on canonical inputs. -/
theorem multiplyBalanced_monomialsSatisfy [Zero R] [Add R] [Mul R] [DecidableEq R]
    (property : Monomial arity → Prop) (left right : List (Term R arity))
    (rightCanonical : Canonical right)
    (products : MonomialsSatisfy
      (fun first => MonomialsSatisfy (fun second => property (Monomial.add first second)) right) left) :
    MonomialsSatisfy property (multiplyBalanced left right) := by
  cases right with
  | nil => cases left <;> exact True.intro
  | cons rightHead rightTail =>
      rw [multiplyBalanced_cons_eq_mergeRowsFuel]
      exact mergeRowsFuel_monomialsSatisfy property left.length _
        (scaleShiftRows_canonical left _ rightCanonical)
        (scaleShiftRows_monomialsSatisfy property left _ products)

/-- Multiplying terms strictly above a canonical head preserves that head at the front. -/
private theorem multiplyTerm_cons_of_above [Zero R] [Add R] [Mul R] [DecidableEq R]
    (term head : Term R arity) (lower : Monomial arity) (input tail : List (Term R arity))
    (headEq : head.monomial = Monomial.add term.monomial lower)
    (above : Above lower input) :
    multiplyTerm term input (head :: tail) = head :: multiplyTerm term input tail := by
  induction input generalizing tail with
  | nil => rfl
  | cons first remaining ih =>
      change multiplyTerm term remaining
        (insert ⟨Monomial.add term.monomial first.monomial, term.coefficient * first.coefficient⟩ (head :: tail)) =
        head :: multiplyTerm term remaining
          (insert ⟨Monomial.add term.monomial first.monomial, term.coefficient * first.coefficient⟩ tail)
      have smaller : Monomial.Less head.monomial (Monomial.add term.monomial first.monomial) :=
        headEq.symm ▸ Monomial.add_less_right term.monomial above.1
      rw [insert_of_above head _ tail smaller]
      exact ih _ above.2

/-- Linear shifted scaling of a canonical list equals accumulating the term products into empty. -/
theorem scaleShift_eq_multiplyTerm [Zero R] [Add R] [Mul R] [DecidableEq R]
    (term : Term R arity) (right : List (Term R arity)) (rightCanonical : Canonical right) :
    scaleShift term right = multiplyTerm term right [] := by
  induction right with
  | nil => rfl
  | cons first remaining ih =>
      unfold scaleShift
      change (if term.coefficient * first.coefficient = 0 then scaleShift term remaining
        else ⟨Monomial.add term.monomial first.monomial, term.coefficient * first.coefficient⟩ ::
          scaleShift term remaining) =
        multiplyTerm term remaining
          (insert ⟨Monomial.add term.monomial first.monomial, term.coefficient * first.coefficient⟩ [])
      unfold insert
      split
      · exact ih rightCanonical.2.2
      · rw [multiplyTerm_cons_of_above term
            ⟨Monomial.add term.monomial first.monomial, term.coefficient * first.coefficient⟩
            first.monomial remaining [] rfl rightCanonical.2.1,
          ih rightCanonical.2.2]

/-- Any associative additive homomorphism preserves `mergePairs` across canonical rows. -/
private theorem mergePairs_hom [Zero R] [Add R] [DecidableEq R] {M : Type u}
    (eqv : M → M → Prop) (zeroVal : M) (addVal : M → M → M)
    (refl : ∀ x, eqv x x)
    (trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z)
    (addCongr : ∀ {a b c d}, eqv a b → eqv c d → eqv (addVal a c) (addVal b d))
    (addAssoc : ∀ x y z, eqv (addVal (addVal x y) z) (addVal x (addVal y z)))
    (eval : List (Term R arity) → M)
    (evalAccumulate : ∀ a b, eqv (eval (accumulate a b)) (addVal (eval a) (eval b))) :
    (rows : List (List (Term R arity))) → AllCanonical rows →
    eqv ((mergePairs rows).foldr (fun row acc => addVal (eval row) acc) zeroVal)
      (rows.foldr (fun row acc => addVal (eval row) acc) zeroVal)
  | [], _ => refl zeroVal
  | [_], _ => refl _
  | first :: second :: remaining, hc => by
      change eqv (addVal (eval (merge first second))
          ((mergePairs remaining).foldr (fun row acc => addVal (eval row) acc) zeroVal))
        (addVal (eval first) (addVal (eval second)
          (remaining.foldr (fun row acc => addVal (eval row) acc) zeroVal)))
      have hm : eqv (eval (merge first second)) (addVal (eval first) (eval second)) := by
        rw [merge_eq_accumulate hc.1 hc.2.1]
        exact evalAccumulate first second
      exact trans
        (addCongr hm (mergePairs_hom eqv zeroVal addVal refl trans addCongr addAssoc eval evalAccumulate
          remaining hc.2.2))
        (addAssoc _ _ _)

/-- Any associative additive homomorphism preserves `mergeRowsLinear` across canonical rows. -/
private theorem mergeRowsLinear_hom [Zero R] [Add R] [DecidableEq R] {M : Type u}
    (eqv : M → M → Prop) (zeroVal : M) (addVal : M → M → M)
    (refl : ∀ x, eqv x x)
    (symm : ∀ {x y}, eqv x y → eqv y x)
    (trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z)
    (addCongr : ∀ {a b c d}, eqv a b → eqv c d → eqv (addVal a c) (addVal b d))
    (addZero : ∀ x, eqv (addVal x zeroVal) x)
    (eval : List (Term R arity) → M)
    (evalNil : eqv (eval []) zeroVal)
    (evalAccumulate : ∀ a b, eqv (eval (accumulate a b)) (addVal (eval a) (eval b))) :
    (rows : List (List (Term R arity))) → AllCanonical rows →
    eqv (eval (mergeRowsLinear rows)) (rows.foldr (fun row acc => addVal (eval row) acc) zeroVal)
  | [], _ => evalNil
  | [first], _ => symm (addZero (eval first))
  | first :: second :: tail, hc => by
      change eqv (eval (merge first (mergeRowsLinear (second :: tail))))
        (addVal (eval first) ((second :: tail).foldr (fun row acc => addVal (eval row) acc) zeroVal))
      rw [merge_eq_accumulate hc.1 (mergeRowsLinear_canonical (second :: tail) hc.2)]
      exact trans (evalAccumulate first _)
        (addCongr (refl _) (mergeRowsLinear_hom eqv zeroVal addVal refl symm trans addCongr addZero
          eval evalNil evalAccumulate (second :: tail) hc.2))

/-- Any associative additive homomorphism preserves `mergeRowsFuel` across canonical rows. -/
private theorem mergeRowsFuel_hom [Zero R] [Add R] [DecidableEq R] {M : Type u}
    (eqv : M → M → Prop) (zeroVal : M) (addVal : M → M → M)
    (refl : ∀ x, eqv x x)
    (symm : ∀ {x y}, eqv x y → eqv y x)
    (trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z)
    (addCongr : ∀ {a b c d}, eqv a b → eqv c d → eqv (addVal a c) (addVal b d))
    (addZero : ∀ x, eqv (addVal x zeroVal) x)
    (addAssoc : ∀ x y z, eqv (addVal (addVal x y) z) (addVal x (addVal y z)))
    (eval : List (Term R arity) → M)
    (evalNil : eqv (eval []) zeroVal)
    (evalAccumulate : ∀ a b, eqv (eval (accumulate a b)) (addVal (eval a) (eval b)))
    (fuel : Nat) (rows : List (List (Term R arity))) (canonical : AllCanonical rows) :
    eqv (eval (mergeRowsFuel fuel rows)) (rows.foldr (fun row acc => addVal (eval row) acc) zeroVal) := by
  induction fuel generalizing rows with
  | zero =>
      exact mergeRowsLinear_hom eqv zeroVal addVal refl symm trans addCongr addZero
        eval evalNil evalAccumulate rows canonical
  | succ fuel ih =>
      cases rows with
      | nil => exact evalNil
      | cons first remaining =>
          cases remaining with
          | nil => exact symm (addZero (eval first))
          | cons second tail =>
              exact trans
                (ih (mergePairs (first :: second :: tail)) (mergePairs_canonical _ canonical))
                (mergePairs_hom eqv zeroVal addVal refl trans addCongr addAssoc eval evalAccumulate _ canonical)

/-- Any commutative associative additive homomorphism reads `multiplyBalanced` identically to `multiply`. -/
theorem multiplyBalanced_hom [Zero R] [Add R] [Mul R] [DecidableEq R] {M : Type u}
    (eqv : M → M → Prop) (zeroVal : M) (addVal : M → M → M)
    (refl : ∀ x, eqv x x)
    (symm : ∀ {x y}, eqv x y → eqv y x)
    (trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z)
    (addCongr : ∀ {a b c d}, eqv a b → eqv c d → eqv (addVal a c) (addVal b d))
    (addZero : ∀ x, eqv (addVal x zeroVal) x)
    (addAssoc : ∀ x y z, eqv (addVal (addVal x y) z) (addVal x (addVal y z)))
    (addComm : ∀ x y, eqv (addVal x y) (addVal y x))
    (eval : List (Term R arity) → M)
    (evalNil : eqv (eval []) zeroVal)
    (evalAccumulate : ∀ a b, eqv (eval (accumulate a b)) (addVal (eval a) (eval b)))
    (rowVal : Term R arity → List (Term R arity) → M)
    (evalMultiplyTerm : ∀ t rs acc, eqv (eval (multiplyTerm t rs acc)) (addVal (rowVal t rs) (eval acc)))
    (left right : List (Term R arity)) (rightCanonical : Canonical right) :
    eqv (eval (multiplyBalanced left right)) (eval (multiply left right [])) := by
  have foldRows : eqv ((scaleShiftRows left right).foldr (fun row acc => addVal (eval row) acc) zeroVal)
      (left.foldr (fun t acc => addVal (rowVal t right) acc) zeroVal) := by
    induction left with
    | nil => exact refl zeroVal
    | cons first remaining ih =>
        change eqv (addVal (eval (scaleShift first right)) _) (addVal (rowVal first right) _)
        rw [scaleShift_eq_multiplyTerm first right rightCanonical]
        have hHead : eqv (eval (multiplyTerm first right [])) (rowVal first right) :=
          trans (evalMultiplyTerm first right [])
            (trans (addCongr (refl _) evalNil) (addZero _))
        exact addCongr hHead ih
  have mulFold : ∀ (xs acc : List (Term R arity)),
      eqv (eval (multiply xs right acc))
        (addVal (xs.foldr (fun t a => addVal (rowVal t right) a) zeroVal) (eval acc)) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        exact symm (trans (addComm zeroVal (eval acc)) (addZero (eval acc)))
    | cons first remaining ih =>
        intro acc
        change eqv (eval (multiply remaining right (multiplyTerm first right acc)))
          (addVal (addVal (rowVal first right) (remaining.foldr (fun t a => addVal (rowVal t right) a) zeroVal))
            (eval acc))
        have step1 := trans (ih (multiplyTerm first right acc))
          (addCongr (refl _) (evalMultiplyTerm first right acc))
        have step2 : eqv
            (addVal (remaining.foldr (fun t a => addVal (rowVal t right) a) zeroVal)
              (addVal (rowVal first right) (eval acc)))
            (addVal (addVal (rowVal first right)
              (remaining.foldr (fun t a => addVal (rowVal t right) a) zeroVal)) (eval acc)) :=
          trans (symm (addAssoc _ _ _)) (addCongr (addComm _ _) (refl _))
        exact trans step1 step2
  cases right with
  | nil =>
      have hMul : ∀ xs : List (Term R arity), multiply xs [] [] = [] := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [hMul left]
      cases left <;> exact refl _
  | cons rightHead rightTail =>
      rw [multiplyBalanced_cons_eq_mergeRowsFuel]
      have lhs := trans
        (mergeRowsFuel_hom eqv zeroVal addVal refl symm trans addCongr addZero addAssoc eval evalNil evalAccumulate
          left.length (scaleShiftRows left (rightHead :: rightTail))
          (scaleShiftRows_canonical left _ rightCanonical))
        foldRows
      have rhs := trans (mulFold left []) (trans (addCongr (refl _) evalNil) (addZero _))
      exact trans lhs (symm rhs)

end Terms

set_option genInjectivity false in
/-- A finite sparse polynomial carrying its canonical monomial and coefficient invariants. -/
structure Sparse (R : Type) [Zero R] (arity : Nat) where
  /-- The original finite, strictly ordered coefficient list. -/
  terms : List (Term R arity)
  /-- Every coefficient is nonzero and every monomial occurs in strict increasing order. -/
  canonical : Terms.Canonical terms

constructive_injectivity Sparse

namespace Sparse

variable {R : Type} [Zero R] [Add R] [DecidableEq R] {arity : Nat}

/-- Canonical zero retains an empty term list at the original arity. -/
@[expose] def zero : Sparse R arity := ⟨[], True.intro⟩

/-- Canonicalize an arbitrary finite coefficient list by insertion into zero. -/
@[expose] def ofTerms (terms : List (Term R arity)) : Sparse R arity :=
  ⟨Terms.accumulate terms [], Terms.accumulate_canonical terms [] True.intro⟩

/-- A scalar polynomial at the displayed original arity. -/
@[expose] def constant (value : R) : Sparse R arity := ofTerms [⟨Monomial.zero arity, value⟩]

/-- A degree-one polynomial at its original finite variable index. -/
@[expose] def atom [One R] (index : Fin arity) : Sparse R arity :=
  ofTerms [⟨Monomial.atom arity index, 1⟩]

/-- Add two canonical polynomials by linear sorted merge of their retained term lists. -/
@[expose] def add (left right : Sparse R arity) : Sparse R arity :=
  ⟨Terms.merge left.terms right.terms, Terms.merge_canonical left.canonical right.canonical⟩

/-- Negate the coefficients and canonically retain the resulting finite terms. -/
@[expose] def neg [Neg R] (input : Sparse R arity) : Sparse R arity :=
  ofTerms (input.terms.map (fun term => ⟨term.monomial, -term.coefficient⟩))

/-- Subtract two finite sparse polynomials by coefficient negation and addition. -/
@[expose] def sub [Neg R] (left right : Sparse R arity) : Sparse R arity := add left (neg right)

/-- Multiply two canonical polynomials by balanced pairwise merging of shifted product rows. -/
@[expose] def mul [Mul R] (left right : Sparse R arity) : Sparse R arity :=
  ⟨Terms.multiplyBalanced left.terms right.terms,
    Terms.multiplyBalanced_canonical left.terms right.terms right.canonical⟩

/-- Compute a natural power using retained repeated finite multiplication. -/
@[expose] def pow [Mul R] [One R] (input : Sparse R arity) : Nat → Sparse R arity
  | 0 => constant 1
  | exponent + 1 => mul input (pow input exponent)

/-- Canonical construction preserves a property of every actual input monomial. -/
theorem ofTerms_monomialsSatisfy (property : Monomial arity → Prop) (terms : List (Term R arity))
    (holds : Terms.MonomialsSatisfy property terms) : Terms.MonomialsSatisfy property (ofTerms terms).terms :=
  Terms.accumulate_monomialsSatisfy property terms [] holds True.intro

/-- Canonical addition preserves a property of each original input monomial. -/
theorem add_monomialsSatisfy (property : Monomial arity → Prop) (left right : Sparse R arity)
    (first : Terms.MonomialsSatisfy property left.terms) (second : Terms.MonomialsSatisfy property right.terms) :
    Terms.MonomialsSatisfy property (left.add right).terms :=
  Terms.merge_monomialsSatisfy property left.canonical right.canonical first second

/-- Canonical multiplication preserves a property of every actual pair of input monomials. -/
theorem mul_monomialsSatisfy [Mul R] (property : Monomial arity → Prop) (left right : Sparse R arity)
    (products : Terms.MonomialsSatisfy
      (fun first => Terms.MonomialsSatisfy (fun second => property (Monomial.add first second)) right.terms)
      left.terms) :
    Terms.MonomialsSatisfy property (left.mul right).terms :=
  Terms.multiplyBalanced_monomialsSatisfy property left.terms right.terms right.canonical products

end Sparse

end Purelib.Polynomial.Multivariate

end
