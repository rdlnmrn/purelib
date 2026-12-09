module

public import Purelib.Polynomial.Multivariate.Evaluation
public import Mathlib.Algebra.Ring.Defs
import Purelib.Tactic.Ring

/-!
# Finite weighted sums of original sparse coefficients

A scalar weight on each original monomial defines a linear reading of the
retained finite coefficient list. Canonical insertion, cancellation and
accumulation preserve this reading, so exact moment calculations can consume
the original normalized polynomial operations.
-/

public section

namespace Purelib.Polynomial.Multivariate

variable {R : Type} [CommRing R] {arity : Nat}

namespace Term

/-- Read the original coefficient times a scalar weight on its same original monomial. -/
@[expose] def weighted (weight : Monomial arity → R) (term : Term R arity) : R :=
  term.coefficient * weight term.monomial

end Term

namespace Terms

/-- Sum scalar weights over the original retained ordered finite coefficient occurrences. -/
@[expose] def weightedSum (weight : Monomial arity → R) : List (Term R arity) → R
  | [] => 0
  | first :: remaining => first.weighted weight + weightedSum weight remaining

/-- Evaluating an original term list weights each original monomial by its value. -/
theorem eval_eq_weightedSum (point : Fin arity → R) (terms : List (Term R arity)) :
    eval point terms = weightedSum (fun monomial => monomial.eval point) terms := by
  induction terms with
  | nil => rfl
  | cons first remaining induction =>
    change first.eval point + eval point remaining =
      first.eval point + weightedSum (fun monomial => monomial.eval point) remaining
    exact congrArg (fun value => first.eval point + value) induction

/-- Canonical insertion preserves the exact weighted reading, including equal-monomial cancellation. -/
theorem weightedSum_insert [DecidableEq R] (weight : Monomial arity → R) (term : Term R arity)
    (terms : List (Term R arity)) :
    weightedSum weight (insert term terms) = term.weighted weight + weightedSum weight terms := by
  induction terms with
  | nil =>
      dsimp only [insert]
      split
      · rename_i zero
        change 0 = term.coefficient * weight term.monomial + 0
        rewrite [zero, zero_mul, add_zero]
        rfl
      · rfl
  | cons first remaining ih =>
      dsimp only [insert]
      split
      · rename_i zero
        change _ = term.coefficient * weight term.monomial + _
        rewrite [zero, zero_mul, zero_add]
        rfl
      · split
        · rfl
        · split
          · rename_i same
            split
            · rename_i cancel
              change weightedSum weight remaining = term.coefficient * weight term.monomial +
                (first.coefficient * weight first.monomial + weightedSum weight remaining)
              rewrite [same, ← add_assoc, ← add_mul, cancel, zero_mul, zero_add]
              rfl
            · change (term.coefficient + first.coefficient) * weight first.monomial + weightedSum weight remaining =
                term.coefficient * weight term.monomial +
                  (first.coefficient * weight first.monomial + weightedSum weight remaining)
              rewrite [same, add_mul, add_assoc]
              rfl
          · change first.weighted weight + weightedSum weight (insert term remaining) =
              term.weighted weight + (first.weighted weight + weightedSum weight remaining)
            rewrite [ih]
            ring0

/-- Canonical accumulation adds the original input and retained accumulator weighted readings. -/
theorem weightedSum_accumulate [DecidableEq R] (weight : Monomial arity → R)
    (input result : List (Term R arity)) :
    weightedSum weight (accumulate input result) = weightedSum weight input + weightedSum weight result := by
  induction input generalizing result with
  | nil => exact (zero_add _).symm
  | cons first remaining ih =>
      change weightedSum weight (accumulate remaining (insert first result)) = _
      rewrite [ih, weightedSum_insert]
      change _ = (first.weighted weight + weightedSum weight remaining) + weightedSum weight result
      ring0

/-- A pointwise original-term weighted identity transports through the same retained finite list map. -/
theorem weightedSum_map (first second : Monomial arity → R) (transform : Term R arity → Term R arity)
    (same : ∀ term, (transform term).weighted first = term.weighted second) (terms : List (Term R arity)) :
    weightedSum first (terms.map transform) = weightedSum second terms := by
  induction terms with
  | nil => rfl
  | cons term remaining ih =>
      change (transform term).weighted first + weightedSum first (remaining.map transform) =
        term.weighted second + weightedSum second remaining
      rewrite [same term, ih]
      rfl

/-- A difference of the same original monomial weights subtracts their finite weighted readings. -/
theorem weightedSum_difference (first second : Monomial arity → R) (terms : List (Term R arity)) :
    weightedSum (fun monomial => first monomial - second monomial) terms =
      weightedSum first terms - weightedSum second terms := by
  induction terms with
  | nil => change (0 : R) = 0 - 0; ring0
  | cons term remaining ih =>
      change term.coefficient * (first term.monomial - second term.monomial) +
          weightedSum (fun monomial => first monomial - second monomial) remaining =
        (term.coefficient * first term.monomial + weightedSum first remaining) -
          (term.coefficient * second term.monomial + weightedSum second remaining)
      rewrite [ih]
      ring0

/-- Negating each original coefficient negates the same finite weighted reading. -/
theorem weightedSum_negated (weight : Monomial arity → R) (terms : List (Term R arity)) :
    weightedSum weight (terms.map (fun term => ⟨term.monomial, -term.coefficient⟩)) = -weightedSum weight terms := by
  induction terms with
  | nil => change (0 : R) = -0; exact neg_zero.symm
  | cons first remaining ih =>
      change -first.coefficient * weight first.monomial + weightedSum weight (remaining.map _) =
        -(first.coefficient * weight first.monomial + weightedSum weight remaining)
      rewrite [ih]
      ring0

/-- Equal original monomial weights preserve the same finite coefficient reading. -/
theorem weightedSum_congr (first second : Monomial arity → R)
    (equal : ∀ monomial, first monomial = second monomial) (terms : List (Term R arity)) :
    weightedSum first terms = weightedSum second terms := by
  induction terms with
  | nil => rfl
  | cons term remaining ih =>
      change term.coefficient * first term.monomial + _ = term.coefficient * second term.monomial + _
      rewrite [equal term.monomial, ih]
      rfl

/-- Zero weights give zero reading for the same original finite coefficient list. -/
theorem weightedSum_zero (terms : List (Term R arity)) : weightedSum (fun _ => 0) terms = 0 := by
  induction terms with
  | nil => rfl
  | cons term remaining ih =>
      change term.coefficient * 0 + weightedSum (fun _ => 0) remaining = 0
      rewrite [mul_zero, ih, add_zero]
      rfl

/-- Adding original monomial weights adds their finite coefficient readings. -/
theorem weightedSum_add_weights (first second : Monomial arity → R) (terms : List (Term R arity)) :
    weightedSum (fun monomial => first monomial + second monomial) terms =
      weightedSum first terms + weightedSum second terms := by
  induction terms with
  | nil => exact (add_zero 0).symm
  | cons term remaining ih =>
      change term.coefficient * (first term.monomial + second term.monomial) + _ =
        (term.coefficient * first term.monomial + _) + (term.coefficient * second term.monomial + _)
      rewrite [ih]
      ring0

/-- A common original scalar factor leaves the same finite weighted sum. -/
theorem weightedSum_scale (factor : R) (weight : Monomial arity → R) (terms : List (Term R arity)) :
    weightedSum (fun monomial => factor * weight monomial) terms = factor * weightedSum weight terms := by
  induction terms with
  | nil => exact (mul_zero factor).symm
  | cons term remaining ih =>
      change term.coefficient * (factor * weight term.monomial) + _ = factor * (term.coefficient * _ + _)
      rewrite [ih]
      ring0

/-- Swapping two original finite coefficient scans preserves their exact doubly weighted reading. -/
theorem weightedSum_swap (weight : Monomial arity → Monomial arity → R)
    (left right : List (Term R arity)) :
    weightedSum (fun first => weightedSum (fun second => weight first second) right) left =
      weightedSum (fun second => weightedSum (fun first => weight first second) left) right := by
  induction left with
  | nil => exact (weightedSum_zero right).symm
  | cons term remaining ih =>
      change term.coefficient * weightedSum (fun second => weight term.monomial second) right +
          weightedSum (fun first => weightedSum (fun second => weight first second) right) remaining =
        weightedSum (fun second => term.coefficient * weight term.monomial second +
          weightedSum (fun first => weight first second) remaining) right
      rewrite [weightedSum_add_weights, weightedSum_scale, ih]
      rfl

/-- One original convolution row reads its coefficient times the same retained right-hand weighted list. -/
theorem weightedSum_multiplyTerm [DecidableEq R] (weight : Monomial arity → R)
    (term : Term R arity) (input result : List (Term R arity)) :
    weightedSum weight (multiplyTerm term input result) =
      term.coefficient * weightedSum (fun monomial => weight (Monomial.add term.monomial monomial)) input +
        weightedSum weight result := by
  induction input generalizing result with
  | nil => exact (by rewrite [weightedSum, mul_zero, zero_add]; rfl)
  | cons first remaining ih =>
      dsimp only [multiplyTerm]
      rewrite [ih, weightedSum_insert]
      change term.coefficient * _ +
          (term.coefficient * first.coefficient * weight (Monomial.add term.monomial first.monomial) + _) =
        term.coefficient * (first.coefficient * weight (Monomial.add term.monomial first.monomial) + _) + _
      ring0

/-- Complete original finite convolution equals the two retained coefficient scans with exponent-addition weights. -/
theorem weightedSum_multiply [DecidableEq R] (weight : Monomial arity → R)
    (left right result : List (Term R arity)) :
    weightedSum weight (multiply left right result) =
      weightedSum (fun first => weightedSum (fun second => weight (Monomial.add first second)) right) left +
        weightedSum weight result := by
  induction left generalizing result with
  | nil => exact (zero_add _).symm
  | cons first remaining ih =>
      dsimp only [multiply]
      rewrite [ih, weightedSum_multiplyTerm]
      change _ + (first.coefficient * _ + _) = (first.coefficient * _ + _) + _
      ring0

/-- Equal weights on the same retained occurrences preserve their original finite coefficient reading. -/
theorem weightedSum_congr_on (first second : Monomial arity → R) (terms : List (Term R arity))
    (same : ∀ term, term ∈ terms → first term.monomial = second term.monomial) :
    weightedSum first terms = weightedSum second terms := by
  induction terms with
  | nil => rfl
  | cons term remaining ih =>
      change term.coefficient * first term.monomial + weightedSum first remaining =
        term.coefficient * second term.monomial + weightedSum second remaining
      rewrite [same term (List.Mem.head _), ih (fun value member => same value (List.Mem.tail _ member))]
      rfl

end Terms

namespace Sparse

/-- Read exact scalar weights from the same original canonical coefficient list. -/
@[expose] def weightedSum (weight : Monomial arity → R) (polynomial : Sparse R arity) : R :=
  Terms.weightedSum weight polynomial.terms

/-- Canonicalization preserves the exact original finite weighted coefficient reading. -/
theorem weightedSum_ofTerms [DecidableEq R] (weight : Monomial arity → R) (terms : List (Term R arity)) :
    weightedSum weight (ofTerms terms) = Terms.weightedSum weight terms := by
  change Terms.weightedSum weight (Terms.accumulate terms []) = _
  rewrite [Terms.weightedSum_accumulate]
  exact add_zero _

/-- Adding original sparse polynomials adds their same finite weighted readings. -/
theorem weightedSum_add [DecidableEq R] (weight : Monomial arity → R) (left right : Sparse R arity) :
    weightedSum weight (add left right) = weightedSum weight left + weightedSum weight right := by
  change Terms.weightedSum weight (Terms.merge left.terms right.terms) = _
  rw [Terms.merge_eq_accumulate left.canonical right.canonical]
  exact Terms.weightedSum_accumulate weight left.terms right.terms

/-- Negating the original polynomial negates its same finite weighted reading. -/
theorem weightedSum_neg [DecidableEq R] (weight : Monomial arity → R) (polynomial : Sparse R arity) :
    weightedSum weight (neg polynomial) = -weightedSum weight polynomial := by
  rewrite [neg, weightedSum_ofTerms]
  exact Terms.weightedSum_negated weight polynomial.terms

/-- Subtracting original sparse polynomials subtracts their same finite weighted readings. -/
theorem weightedSum_sub [DecidableEq R] (weight : Monomial arity → R) (left right : Sparse R arity) :
    weightedSum weight (sub left right) = weightedSum weight left - weightedSum weight right := by
  rewrite [sub, weightedSum_add, weightedSum_neg]
  exact (sub_eq_add_neg _ _).symm

/-- Equal actual original monomial weights preserve the same canonical polynomial reading. -/
theorem weightedSum_congr (polynomial : Sparse R arity) (first second : Monomial arity → R)
    (equal : ∀ monomial, first monomial = second monomial) :
    polynomial.weightedSum first = polynomial.weightedSum second :=
  Terms.weightedSum_congr first second equal polynomial.terms

/-- Adding monomial weights adds their same original polynomial readings. -/
theorem weightedSum_add_weights (polynomial : Sparse R arity) (first second : Monomial arity → R) :
    polynomial.weightedSum (fun monomial => first monomial + second monomial) =
      polynomial.weightedSum first + polynomial.weightedSum second :=
  Terms.weightedSum_add_weights first second polynomial.terms

/-- The original sparse constant reads its retained scalar times the original constant-monomial weight. -/
theorem weightedSum_constant [DecidableEq R] (weight : Monomial arity → R) (value : R) :
    weightedSum weight (constant value) = value * weight (Monomial.zero arity) := by
  rewrite [constant, weightedSum_ofTerms]
  change value * weight (Monomial.zero arity) + 0 = _
  exact add_zero _

/-- Original sparse multiplication reads its two finite coefficient scans with the actual exponent-sum weight. -/
theorem weightedSum_mul [DecidableEq R] (weight : Monomial arity → R) (left right : Sparse R arity) :
    weightedSum weight (mul left right) =
      left.weightedSum (fun first => right.weightedSum (fun second => weight (Monomial.add first second))) := by
  change Terms.weightedSum weight (Terms.multiplyBalanced left.terms right.terms) = _
  rw [Terms.multiplyBalanced_hom Eq 0 (· + ·) (fun _ => rfl) Eq.symm Eq.trans
    (fun h1 h2 => congrArg₂ (· + ·) h1 h2) add_zero add_assoc add_comm
    (Terms.weightedSum weight) rfl (Terms.weightedSum_accumulate weight)
    (fun t rs => t.coefficient * Terms.weightedSum (fun second => weight (Monomial.add t.monomial second)) rs)
    (Terms.weightedSum_multiplyTerm weight) left.terms right.terms right.canonical]
  rewrite [Terms.weightedSum_multiply]
  exact add_zero _

end Sparse

end Purelib.Polynomial.Multivariate
