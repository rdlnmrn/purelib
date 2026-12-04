module

public import Purelib.Polynomial.Multivariate.Sparse.Coefficients
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Bounds from a finite nonnegative polynomial coefficient partition

The original basis terms supply the exact weights. Dividing the
original polynomial's coefficients by the corresponding basis
coefficients produces the candidate values. The checker retains them
and verifies reconstruction using the original canonical term lists.
-/

namespace Purelib.Polynomial.Multivariate.Sparse.CoefficientPartition

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)

variable {arity : Nat}

/-- Every original basis coefficient is strictly positive. -/
@[expose] public def Positive : List (Term Rational arity) → Prop
  | [] => True
  | term :: tail => 0 < term.coefficient ∧ Positive tail

/-- Decide positivity in the actual original basis order. -/
private def decidePositive : (terms : List (Term Rational arity)) → Decidable (Positive terms)
  | [] => isTrue True.intro
  | term :: tail =>
    letI := decidePositive tail
    inferInstanceAs (Decidable (0 < term.coefficient ∧ Positive tail))

/-- Multiply the normalized value by its original weight coefficient. -/
@[expose] public def scaled (row : Term Rational arity × Rational) : Term Rational arity :=
  ⟨row.1.monomial, row.1.coefficient * row.2⟩

set_option genInjectivity false in
/-- Retain the original basis terms, the ratios attempted on them, and the resulting reconstruction. -/
public structure Candidate (basis : Sparse Rational arity) where
  /-- Base term and its proposed scalar value in the original basis order. -/
  rows : List (Term Rational arity × Rational)
  /-- The unscaled terms are exactly the original basis term bank. -/
  basisTerms : rows.map Prod.fst = basis.terms
  /-- The reconstructed original polynomial candidate. -/
  reconstructed : Sparse Rational arity
  /-- The reconstruction uses the same cached ratios. -/
  reconstruction : reconstructed = Sparse.ofTerms (rows.map scaled)

set_option genInjectivity false in
/-- A finite coefficient partition reconstructs the source with positive original weight coefficients. -/
public structure Checked (source basis : Sparse Rational arity) where
  /-- The actual retained rows and reconstructed table. -/
  candidate : Candidate basis
  /-- The original basis coefficients are all positive. -/
  positive : Positive basis.terms
  /-- The reconstructed and source term lists match exactly. -/
  sameTerms : candidate.reconstructed.terms = source.terms

set_option genInjectivity false in
/-- Retain the actual attempted coefficient table whether or not its checks succeed. -/
public inductive Inspection (source basis : Sparse Rational arity) where
  /-- The checked nonnegative weight decomposition. -/
  | accepted (saved : Checked source basis)
  /-- The original basis fails the positive-coefficient predicate. -/
  | nonpositive (candidate : Candidate basis) (failed : ¬ Positive basis.terms)
  /-- The attempted reconstruction differs from the original canonical source. -/
  | reconstruction (candidate : Candidate basis) (different : candidate.reconstructed.terms ≠ source.terms)

/-- Read the actual source coefficient at each original basis monomial and verify reconstruction. -/
public def inspect (source basis : Sparse Rational arity) : Inspection source basis :=
  let ratios := fun term : Term Rational arity => (term, source.coefficient term.monomial / term.coefficient)
  let rows := basis.terms.map ratios
  let reconstructed := Sparse.ofTerms (rows.map scaled)
  let candidate : Candidate basis := ⟨rows, by
    unfold rows
    induction basis.terms with
    | nil => rfl
    | cons first tail ih =>
      change first :: (tail.map ratios).map Prod.fst = first :: tail
      exact congrArg (List.cons first) ih, reconstructed, rfl⟩
  match decidePositive basis.terms with
  | isFalse failed => .nonpositive candidate failed
  | isTrue positive =>
    if same : reconstructed.terms = source.terms then .accepted ⟨candidate, positive, same⟩
    else .reconstruction candidate same

/-- Evaluating a monomial on nonnegative original variables gives a nonnegative weight factor. -/
private theorem monomial_nonneg : {arity : Nat} → (monomial : Monomial arity) →
    (point : Fin arity → Rational) → (∀ axis, 0 ≤ point axis) → 0 ≤ monomial.eval point
  | 0, .nil, _, _ => (by decide +kernel : (0 : Rational) ≤ 1)
  | _ + 1, .cons exponent tail, point, positive =>
    Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (positive 0) exponent)
      (monomial_nonneg tail (fun axis => point axis.succ) (fun axis => positive axis.succ))

/-- An original basis term with positive coefficient is nonnegative at nonnegative weights. -/
public theorem basisWeight_nonnegative (term : Term Rational arity) (positive : 0 < term.coefficient)
    (point : Fin arity → Rational) (nonnegative : ∀ axis, 0 ≤ point axis) : 0 ≤ term.eval point :=
  Arithmetic.mul_nonneg_direct positive.le (monomial_nonneg term.monomial point nonnegative)

/-- A factor outside the allowed support kills its original monomial on the zero-extended environment. -/
private theorem monomial_zero : {arity : Nat} → (monomial : Monomial arity) →
    (available : Fin arity → Prop) → [∀ axis, Decidable (available axis)] →
    (point : Fin arity → Rational) → (∀ axis, ¬ available axis → point axis = 0) →
    ¬ monomial.Supported available → monomial.eval point = 0
  | 0, .nil, _, _, _, _, impossible => (impossible True.intro).elim
  | _ + 1, .cons exponent tail, available, decideAvailable, point, outside, missing => by
    have absent : ¬ ((exponent = 0 ∨ available 0) ∧ tail.Supported (fun axis => available axis.succ)) := missing
    change point 0 ^ exponent * tail.eval (fun axis => point axis.succ) = 0
    by_cases head : exponent = 0 ∨ available 0
    · have zero := monomial_zero tail (fun axis => available axis.succ) (fun axis => point axis.succ)
        (fun axis => outside axis.succ) (fun present => absent ⟨head, present⟩)
      rw [zero, mul_zero]
    · have zero := outside 0 (fun present => head (Or.inr present))
      cases exponent with
      | zero => exact (head (Or.inl rfl)).elim
      | succ exponent => rw [zero, pow_succ, mul_zero, zero_mul]

/-- Fold the original selected coefficients into a closed hull with the supplied initial value. -/
private def hullRows (available : Fin arity → Prop) [∀ axis, Decidable (available axis)] (initial : Rational) :
    List (Term Rational arity × Rational) → Bounds
  | [] => Interval.Arithmetic.constant initial
  | row :: tail =>
    let rest := hullRows available initial tail
    if row.1.monomial.Supported available then
      Interval.Arithmetic.hull (Interval.Arithmetic.constant row.2) rest
    else rest

/-- Every original active ratio belongs to the computed hull. -/
private theorem hullRows_mem (available : Fin arity → Prop) [∀ axis, Decidable (available axis)]
    (initial : Rational) (rows : List (Term Rational arity × Rational))
    {row : Term Rational arity × Rational} (member : row ∈ rows) (active : row.1.monomial.Supported available) :
    (hullRows available initial rows).Contains row.2 := by
  induction rows with
  | nil => cases member
  | cons first tail ih =>
    cases member with
    | head =>
      unfold hullRows
      rw [ite_eq_left active]
      exact Interval.Arithmetic.hull_contains_left _ _ ⟨le_rfl, le_rfl⟩
    | tail _ member =>
      unfold hullRows
      split
      · exact Interval.Arithmetic.hull_contains_right _ _ (ih member)
      · exact ih member

/-- Multiply interval endpoints by the total original basis reading to bound the scaled coefficient sum. -/
private theorem weighted_bounds (rows : List (Term Rational arity × Rational))
    (positive : Positive (rows.map Prod.fst)) (interval : Bounds)
    (available : Fin arity → Prop) [∀ axis, Decidable (available axis)] (point : Fin arity → Rational)
    (nonnegative : ∀ axis, 0 ≤ point axis) (outside : ∀ axis, ¬ available axis → point axis = 0)
    (ratios : ∀ row, row ∈ rows → row.1.monomial.Supported available → interval.Contains row.2) :
    let total := Terms.eval point (rows.map Prod.fst)
    let value := Terms.eval point (rows.map scaled)
    interval.lower * total ≤ value ∧ value ≤ interval.upper * total := by
  induction rows with
  | nil =>
    change interval.lower * 0 ≤ 0 ∧ 0 ≤ interval.upper * 0
    rw [mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  | cons first tail ih =>
    let weight := first.1.eval point
    let term := (scaled first).eval point
    let total := Terms.eval point (tail.map Prod.fst)
    let rest := Terms.eval point (tail.map scaled)
    have pos : 0 < first.1.coefficient ∧ Positive (tail.map Prod.fst) := positive
    have paid : interval.lower * weight ≤ term ∧ term ≤ interval.upper * weight := by
      by_cases active : first.1.monomial.Supported available
      · have inside := ratios first (List.mem_cons_self ..) active
        have weightNonnegative : 0 ≤ weight := basisWeight_nonnegative first.1 pos.1 point nonnegative
        have same : term = first.2 * weight := by
          dsimp only [term, weight, scaled, Term.eval]
          ring1
        rw [same]
        exact ⟨Arithmetic.mul_le_mul_of_nonneg_right_direct inside.1 weightNonnegative,
          Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2 weightNonnegative⟩
      · have zero := monomial_zero first.1.monomial available point outside active
        have noWeight : weight = 0 := by
          change first.1.coefficient * first.1.monomial.eval point = 0
          rw [zero, mul_zero]
        have noTerm : term = 0 := by
          change (first.1.coefficient * first.2) * first.1.monomial.eval point = 0
          rw [zero, mul_zero]
        rw [noWeight, noTerm, mul_zero, mul_zero]
        exact ⟨le_rfl, le_rfl⟩
    have remaining := ih pos.2 (fun row member => ratios row (List.mem_cons_of_mem _ member))
    change interval.lower * (weight + total) ≤ term + rest ∧ term + rest ≤ interval.upper * (weight + total)
    rw [mul_add, mul_add]
    exact ⟨Arithmetic.add_le_add_direct paid.1 remaining.1, Arithmetic.add_le_add_direct paid.2 remaining.2⟩

namespace Checked

variable {source basis : Sparse Rational arity}

/-- Evaluating the checked rows at any original weight vector reconstructs the actual source reading. -/
public theorem evaluation (saved : Checked source basis) (point : Fin arity → Rational) :
    Terms.eval point (saved.candidate.rows.map scaled) = source.eval point := by
  calc
    _ = (Sparse.ofTerms (saved.candidate.rows.map scaled)).eval point := (Sparse.eval_ofTerms point _).symm
    _ = saved.candidate.reconstructed.eval point := congrArg (Sparse.eval point) saved.candidate.reconstruction.symm
    _ = _ := Sparse.eval_eq_of_terms_eq point saved.sameTerms

/-- The computed interval keeps the original normalized coefficients supported on the selected variables. -/
public def bounds (saved : Checked source basis) (available : Fin arity → Prop)
    [∀ axis, Decidable (available axis)] (initial : Rational) : Bounds :=
  hullRows available initial saved.candidate.rows

/-- At normalized supported inputs the retained interval encloses the original source polynomial. -/
public theorem bounds_contains (saved : Checked source basis) (available : Fin arity → Prop)
    [∀ axis, Decidable (available axis)] (initial : Rational) (point : Fin arity → Rational)
    (nonnegative : ∀ axis, 0 ≤ point axis) (outside : ∀ axis, ¬ available axis → point axis = 0)
    (normalized : basis.eval point = 1) :
    (saved.bounds available initial).Contains (source.eval point) := by
  let candidate := saved.candidate
  let rows := candidate.rows
  let interval := saved.bounds available initial
  have positive : Positive (rows.map Prod.fst) := candidate.basisTerms.symm ▸ saved.positive
  have paid := weighted_bounds rows positive interval available point nonnegative outside
    (fun _ member active => hullRows_mem available initial rows member active)
  change interval.lower * Terms.eval point (rows.map Prod.fst) ≤ Terms.eval point (rows.map scaled) ∧
    Terms.eval point (rows.map scaled) ≤ interval.upper * Terms.eval point (rows.map Prod.fst) at paid
  have weightRead : Terms.eval point (rows.map Prod.fst) = 1 :=
    (congrArg (Terms.eval point) candidate.basisTerms).trans normalized
  rw [weightRead, saved.evaluation point, mul_one, mul_one] at paid
  exact paid

end Checked

end Purelib.Polynomial.Multivariate.Sparse.CoefficientPartition
