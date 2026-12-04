module

public import Purelib.Polynomial.Multivariate.Rational.Homogeneous
public import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Replicate
import Purelib.Data.Nat.Order
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact factors of a sparse rational quadratic

The degree check reads the original canonical coefficient list. Each
accepted monomial supplies its original variable occurrences to two
factor slots. An unused slot reads one. The symmetric evaluation of
these slots gives the ordered coefficient between two original points.
-/

namespace Purelib.Polynomial.Multivariate

open Purelib.Data.Rat.Fraction (Rational)

namespace Sparse.Quadratic

set_option genInjectivity false in
/-- The original coefficient and at most two original indices of one monomial. -/
public structure Term (arity : Nat) where
  /-- The original retained sparse coefficient. -/
  coefficient : Rational
  /-- The first original variable occurrence, or a unit factor. -/
  first : Option (Fin arity)
  /-- The second original variable occurrence, or a unit factor. -/
  last : Option (Fin arity)

/-- Read the original variable or the unit factor if the slot is empty. -/
@[expose] public def factor {arity : Nat} (point : Fin arity → Rational) : Option (Fin arity) → Rational
  | none => 1
  | some axis => point axis

/-- Evaluate the retained coefficient and both original factors at one point. -/
@[expose] public def Term.eval {arity : Nat} (term : Term arity) (point : Fin arity → Rational) : Rational :=
  term.coefficient * (factor point term.first * factor point term.last)

/-- The symmetric coefficient of this term at two displayed points. -/
@[expose] public def Term.pair {arity : Nat} (term : Term arity) (first last : Fin arity → Rational) : Rational :=
  term.coefficient * ((1 / 2 : Rational) *
    (factor first term.first * factor last term.last + factor first term.last * factor last term.first))

/-- Read the scalar sum of the retained factored terms. -/
@[expose] public def evaluateTerms {arity : Nat} (point : Fin arity → Rational) : List (Term arity) → Rational
  | [] => 0
  | term :: remaining => term.eval point + evaluateTerms point remaining

/-- Sum the symmetric coefficients of the retained factored terms at the original pair. -/
@[expose] public def pairTerms {arity : Nat} (first last : Fin arity → Rational) : List (Term arity) → Rational
  | [] => 0
  | term :: remaining => term.pair first last + pairTerms first last remaining

/-- Repeat each original variable exactly as often as its exponent. -/
private def occurrences : {arity : Nat} → Monomial arity → List (Fin arity)
  | 0, .nil => []
  | _ + 1, .cons exponent rest => List.replicate exponent 0 ++ (occurrences rest).map Fin.succ

/-- The number of original variable occurrences is the original total degree. -/
private theorem occurrences_length : {arity : Nat} → (monomial : Monomial arity) →
    (occurrences monomial).length = monomial.totalDegree
  | 0, .nil => rfl
  | _ + 1, .cons exponent rest => by
    change (List.replicate exponent (0 : Fin (_ + 1)) ++ (occurrences rest).map Fin.succ).length =
      exponent + rest.totalDegree
    rw [Purelib.Data.List.Append.length_append, Purelib.Data.List.Replicate.length_replicate,
      Purelib.Data.List.Map.length_map, occurrences_length rest]

/-- Multiply the original coordinates in their retained occurrence order. -/
private def evaluateOccurrences {arity : Nat} (point : Fin arity → Rational) : List (Fin arity) → Rational
  | [] => 1
  | axis :: remaining => point axis * evaluateOccurrences point remaining

/-- The reading of appended occurrences is the product of the two original readings. -/
private theorem evaluate_append {arity : Nat} (point : Fin arity → Rational)
    (left right : List (Fin arity)) :
    evaluateOccurrences point (left ++ right) = evaluateOccurrences point left * evaluateOccurrences point right := by
  induction left with
  | nil => exact (one_mul _).symm
  | cons axis tail ih =>
    change point axis * evaluateOccurrences point (tail ++ right) =
      (point axis * evaluateOccurrences point tail) * evaluateOccurrences point right
    rw [ih, mul_assoc]

/-- Reading all repeated copies of one coordinate gives its original power. -/
private theorem evaluate_replicate {arity : Nat} (point : Fin arity → Rational) (axis : Fin arity) :
    (exponent : Nat) → evaluateOccurrences point (List.replicate exponent axis) = point axis ^ exponent
  | 0 => rfl
  | exponent + 1 => by
    change point axis * evaluateOccurrences point (List.replicate exponent axis) = point axis ^ (exponent + 1)
    rw [evaluate_replicate point axis exponent, pow_succ]
    exact mul_comm _ _

/-- Successor occurrences read the same coordinates in the remaining original environment. -/
private theorem evaluate_successors {arity : Nat} (point : Fin (arity + 1) → Rational) :
    (indices : List (Fin arity)) →
      evaluateOccurrences point (indices.map Fin.succ) =
        evaluateOccurrences (fun index => point index.succ) indices
  | [] => rfl
  | first :: rest => by
    change point first.succ * evaluateOccurrences point (rest.map Fin.succ) =
      point first.succ * evaluateOccurrences (fun index => point index.succ) rest
    rw [evaluate_successors point rest]

/-- Reading all original occurrences gives exactly the original monomial evaluation. -/
private theorem occurrences_eval : {arity : Nat} → (monomial : Monomial arity) →
    (point : Fin arity → Rational) → evaluateOccurrences point (occurrences monomial) = monomial.eval point
  | 0, .nil, _ => rfl
  | _ + 1, .cons exponent rest, point => by
    change evaluateOccurrences point (List.replicate exponent 0 ++ (occurrences rest).map Fin.succ) =
      point 0 ^ exponent * rest.eval (fun index => point index.succ)
    rw [evaluate_append, evaluate_replicate, evaluate_successors, occurrences_eval]

/-- A list of at most two original indices supplies the two actual factor slots. -/
private def slots {arity : Nat} :
    (indices : List (Fin arity)) → indices.length ≤ 2 →
      {pair : Option (Fin arity) × Option (Fin arity) //
        ∀ point, evaluateOccurrences point indices = factor point pair.1 * factor point pair.2}
  | [], _ => ⟨(none, none), fun _ => (one_mul _).symm⟩
  | [first], _ => ⟨(some first, none), fun _ => rfl⟩
  | [first, last], _ =>
    ⟨(some first, some last), fun point => by
      change point first * (point last * 1) = point first * point last
      rw [mul_one]⟩
  | _ :: _ :: _ :: tail, short => False.elim (by
      change tail.length + 3 ≤ 2 at short
      omega0)

/-- Compile the original coefficient and both factor slots of one accepted term. -/
private def prepareTerm {arity : Nat} (term : Multivariate.Term Rational arity)
    (small : term.monomial.totalDegree ≤ 2) :
    {saved : Term arity // ∀ point, saved.eval point = Multivariate.Term.eval point term} :=
  let indices := occurrences term.monomial
  let pair := slots indices ((occurrences_length term.monomial).trans_le small)
  ⟨⟨term.coefficient, pair.val.1, pair.val.2⟩, fun point =>
    congrArg (fun value => term.coefficient * value) ((pair.property point).symm.trans
      (occurrences_eval term.monomial point))⟩

/-- Compile the same original ordered term bank and retain its scalar readback. -/
private def prepareTerms {arity : Nat} :
    (terms : List (Multivariate.Term Rational arity)) → Terms.totalDegree terms ≤ 2 →
      {saved : List (Term arity) // ∀ point, evaluateTerms point saved = Terms.eval point terms}
  | [], _ => ⟨[], fun _ => rfl⟩
  | first :: remaining, bounded =>
    let firstBound := (Purelib.Data.Nat.Order.le_max_left first.monomial.totalDegree
      (Terms.totalDegree remaining)).trans bounded
    let restBound := (Purelib.Data.Nat.Order.le_max_right first.monomial.totalDegree
      (Terms.totalDegree remaining)).trans bounded
    let firstSaved := prepareTerm first firstBound
    let restSaved := prepareTerms remaining restBound
    ⟨firstSaved.val :: restSaved.val, fun point =>
      congrArg₂ (· + ·) (firstSaved.property point) (restSaved.property point)⟩

end Sparse.Quadratic

namespace Sparse

set_option genInjectivity false in
/-- A retained factor plan for the original sparse rational quadratic.

The executable entries are the original coefficient and the two
variable slots for each canonical term in order. Their scalar reading
is the exact original polynomial evaluation.
-/
public structure Quadratic {arity : Nat} (polynomial : Sparse Rational arity) where
  /-- The original terms with their two factor slots. -/
  terms : List (Quadratic.Term arity)
  /-- The retained terms read the actual original polynomial. -/
  eval_eq : ∀ point, Quadratic.evaluateTerms point terms = polynomial.eval point

namespace Quadratic

/-- The exact symmetric coefficient of the original accepted equation at two supplied points. -/
@[expose] public def coefficient {arity : Nat} {polynomial : Sparse Rational arity} (saved : Quadratic polynomial)
    (first last : Fin arity → Rational) : Rational :=
  pairTerms first last saved.terms

/-- Compile the original term bank when its actual maximum total degree is at most two. -/
public def ofDegree {arity : Nat} (polynomial : Sparse Rational arity) (degree : polynomial.totalDegree ≤ 2) :
    Quadratic polynomial :=
  let saved := prepareTerms polynomial.terms degree
  ⟨saved.val, saved.property⟩

set_option genInjectivity false in
/-- The actual retained term bank supplies two factors per term or has larger degree. -/
public inductive Inspection {arity : Nat} (polynomial : Sparse Rational arity) where
  /-- A retained plan reading the exact original equation. -/
  | accepted (saved : Quadratic polynomial)
  /-- The actual maximum degree of a retained term is greater than two. -/
  | higherDegree (above : 2 < polynomial.totalDegree)

/-- Check the original polynomial degree and retain its compiled factors on success. -/
public def inspect {arity : Nat} (polynomial : Sparse Rational arity) : Inspection polynomial :=
  if bounded : polynomial.totalDegree ≤ 2 then .accepted (ofDegree polynomial bounded)
  else .higherDegree (Nat.lt_of_not_ge bounded)

end Quadratic

end Sparse

end Purelib.Polynomial.Multivariate
