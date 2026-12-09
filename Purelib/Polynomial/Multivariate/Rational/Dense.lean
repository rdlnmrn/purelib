module

public import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Leading
import Purelib.Polynomial.Multivariate.Rational.Homogeneous
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-!
# Original dense coefficients in a retained sparse coordinate

One original coordinate polynomial is computed before the finite Horner
fold. Every original descending coefficient advances the same retained
sparse accumulator. The evaluation law consumes that original dense table;
there is no coefficient fitting or evaluation-extensionality argument.
-/

public section

namespace Purelib.Polynomial.Multivariate.Sparse

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_zero sumFin_add sumFin_mul_left sumFin_congr)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Convert an original descending rational coefficient table at one retained original sparse coordinate. -/
@[expose] def ofDense {arity : Nat} (index : Fin arity) (polynomial : DensePolynomial Rational) :
    Sparse Rational arity :=
  let coordinate := atom index
  polynomial.coeffs.foldl (fun accumulated coefficient => add (mul accumulated coordinate) (constant coefficient))
    (constant 0)

/-- Evaluating each actual sparse Horner step retains the same original coefficient scan and scalar accumulator. -/
private theorem eval_horner {arity : Nat} (environment : Fin arity → Rational) (coordinate : Sparse Rational arity)
    (coefficients : List Rational) (accumulated : Sparse Rational arity) :
    eval environment
      (coefficients.foldl (fun previous coefficient => add (mul previous coordinate) (constant coefficient))
        accumulated) =
      coefficients.foldl (fun previous coefficient => previous * eval environment coordinate + coefficient)
        (eval environment accumulated) := by
  induction coefficients generalizing accumulated with
  | nil => rfl
  | cons coefficient remaining induction =>
      dsimp only [List.foldl_cons]
      rewrite [induction, eval_add, eval_mul, eval_constant]
      rfl

/-- The actual converted sparse table reads the same original dense polynomial at the original coordinate. -/
theorem ofDense_eval {arity : Nat} (index : Fin arity) (polynomial : DensePolynomial Rational)
    (environment : Fin arity → Rational) :
    eval environment (ofDense index polynomial) = polynomial.eval (environment index) := by
  dsimp only [ofDense]
  rewrite [eval_horner, eval_atom, eval_constant]
  rfl

/-- The original coordinate quotient reads the same genuine sparse coordinate partial. -/
private theorem coordinate_partial (environment : Fin 2 → Rational) (coordinate direction : Fin 2) :
    eval environment (derivative direction (atom coordinate)) = if coordinate = direction then 1 else 0 :=
  (RationalFunction.derivative_eval_ofPolynomial direction environment (atom coordinate)).symm.trans
    (RationalFunction.derivative_eval_coordinate environment coordinate direction)

/-- The actual sparse Horner value and matching coordinate partial follow the same original dense derivative scan. -/
private theorem eval_horner_jet (environment : Fin 2 → Rational) (coordinate : Fin 2)
    (coefficients : List Rational) (accumulated : Sparse Rational 2) :
    let result := coefficients.foldl
      (fun previous coefficient => add (mul previous (atom coordinate)) (constant coefficient)) accumulated
    (eval environment result, eval environment (derivative coordinate result)) =
      coefficients.foldl (Dense.Derivative.evalDerivativeStep (environment coordinate))
        (eval environment accumulated, eval environment (derivative coordinate accumulated)) := by
  induction coefficients generalizing accumulated with
  | nil => rfl
  | cons coefficient remaining induction =>
      dsimp only [List.foldl_cons]
      rewrite [induction]
      apply congrArg (fun state => remaining.foldl
        (Dense.Derivative.evalDerivativeStep (environment coordinate)) state)
      apply Prod.ext
      · rewrite [eval_add, eval_mul, eval_atom, eval_constant]
        rfl
      · rewrite [eval_partial_add, eval_partial_mul, eval_partial_constant, eval_atom, coordinate_partial,
          ite_eq_left rfl]
        change _ = eval environment (derivative coordinate accumulated) * environment coordinate +
          eval environment accumulated
        ring1

/-- A zero other-coordinate partial remains zero throughout the same actual sparse Horner scan. -/
private theorem eval_horner_other (environment : Fin 2 → Rational) (coordinate direction : Fin 2)
    (different : coordinate ≠ direction) (coefficients : List Rational) (accumulated : Sparse Rational 2)
    (zero : eval environment (derivative direction accumulated) = 0) :
    eval environment (derivative direction (coefficients.foldl
      (fun previous coefficient => add (mul previous (atom coordinate)) (constant coefficient)) accumulated)) = 0 := by
  induction coefficients generalizing accumulated with
  | nil => exact zero
  | cons coefficient remaining induction =>
      dsimp only [List.foldl_cons]
      apply induction
      rewrite [eval_partial_add, eval_partial_mul, eval_partial_constant, coordinate_partial,
          ite_eq_right different, zero]
      ring1

/-- Genuine coordinate differentiation of the actual converted table reads the original dense derivative or zero.

The original sparse product rule differentiates each retained Horner step.
The matching direction follows the original dense value/derivative scan;
the other direction keeps its zero derivative through that same scan.
-/
theorem ofDense_partial (coordinate direction : Fin 2) (polynomial : DensePolynomial Rational)
    (environment : Fin 2 → Rational) :
    eval environment (derivative direction (ofDense coordinate polynomial)) =
      if coordinate = direction then (Dense.Derivative.derivative polynomial).eval (environment coordinate) else 0 := by
  by_cases same : coordinate = direction
  · cases same
    rewrite [ite_eq_left rfl, Dense.Derivative.eval_derivative]
    have actual := eval_horner_jet environment coordinate polynomial.coeffs (constant 0)
    rewrite [eval_constant, eval_partial_constant] at actual
    exact congrArg Prod.snd actual
  · rewrite [ite_eq_right same]
    exact eval_horner_other environment coordinate direction same polynomial.coeffs (constant 0)
      (eval_partial_constant direction environment 0)

/-- Multiply the retained dense accumulator by one original coordinate a finite number of times. -/
private def multiplyCoordinate (coordinate : DensePolynomial Rational) : Nat → DensePolynomial Rational →
    DensePolynomial Rational
  | 0, accumulated => accumulated
  | exponent + 1, accumulated => multiplyCoordinate coordinate exponent (accumulated * coordinate)

/-- The same finite dense coordinate multiplications retain their actual scalar power. -/
private theorem multiplyCoordinate_eval (coordinate : DensePolynomial Rational) (point : Rational) :
    ∀ exponent accumulated, (multiplyCoordinate coordinate exponent accumulated).eval point =
      accumulated.eval point * coordinate.eval point ^ exponent
  | 0, accumulated => by
      rewrite [pow_zero, mul_one]
      rfl
  | exponent + 1, accumulated => by
      dsimp only [multiplyCoordinate]
      rewrite [multiplyCoordinate_eval, DensePolynomial.eval_mul, pow_succ]
      exact (Purelib.Data.Rat.Fraction.Field.mul_assoc _ _ _).trans
        (congrArg (fun value => accumulated.eval point * value)
          (Purelib.Data.Rat.Fraction.Field.mul_comm _ _))

/-- Substitute the same dense coordinate tables into the original finite monomial. -/
private def monomialDense : {arity : Nat} → Monomial arity →
    (Fin arity → DensePolynomial Rational) → DensePolynomial Rational
  | 0, .nil, _ => DensePolynomial.constant 1
  | _ + 1, .cons exponent tail, coordinates =>
      let retained := monomialDense tail (fun index => coordinates index.succ)
      multiplyCoordinate (coordinates 0) exponent retained

/-- Original dense monomial substitution reads the same actual finite coordinates. -/
private theorem monomialDense_eval {arity : Nat} (monomial : Monomial arity)
    (coordinates : Fin arity → DensePolynomial Rational) (point : Rational) :
    (monomialDense monomial coordinates).eval point =
      monomial.eval (fun index => (coordinates index).eval point) := by
  induction monomial with
  | nil => exact DensePolynomial.eval_constant 1 point
  | cons exponent tail ih =>
      change (multiplyCoordinate (coordinates 0) exponent _).eval point = _
      rewrite [multiplyCoordinate_eval, ih]
      exact Purelib.Data.Rat.Fraction.Field.mul_comm _ _

/-- Read the original ordered sparse terms into the supplied dense coordinate tables. -/
private def termsDense {arity : Nat} (coordinates : Fin arity → DensePolynomial Rational) :
    List (Term Rational arity) → DensePolynomial Rational
  | [] => DensePolynomial.constant 0
  | first :: remaining =>
      let monomial := monomialDense first.monomial coordinates
      let head := DensePolynomial.scale first.coefficient monomial
      let tail := termsDense coordinates remaining
      head + tail

/-- The same ordered dense substitution reads the original sparse coefficient sum. -/
private theorem termsDense_eval {arity : Nat} (terms : List (Term Rational arity))
    (coordinates : Fin arity → DensePolynomial Rational) (point : Rational) :
    (termsDense coordinates terms).eval point =
      Terms.eval (fun index => (coordinates index).eval point) terms := by
  induction terms with
  | nil => exact DensePolynomial.eval_constant 0 point
  | cons first remaining ih =>
      dsimp only [termsDense]
      rewrite [DensePolynomial.eval_add, DensePolynomial.eval_scale,
        monomialDense_eval, ih]
      rfl

/-- Substitute supplied original dense coordinate tables into the actual original sparse polynomial.

Each original coefficient and finite exponent vector is consumed once in
its ordered term fold. The returned original dense polynomial retains the
actual substituted tables, with no coefficient fitting or function equality.
-/
def toDense {arity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → DensePolynomial Rational) : DensePolynomial Rational :=
  termsDense coordinates polynomial.terms

/-- The actual dense substitution evaluates to the original sparse polynomial at the same coordinate readings. -/
theorem toDense_eval {arity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → DensePolynomial Rational) (point : Rational) :
    (toDense polynomial coordinates).eval point =
      polynomial.eval (fun index => (coordinates index).eval point) :=
  termsDense_eval polynomial.terms coordinates point

/-- A nonempty original sparse term bank produces its same normalized dense substitution.

The retained ordered substitution finishes with the original dense sum,
which normalizes its result. The empty zero-term bank remains a distinct
display case; no coefficient table or substitution is reconstructed.
-/
theorem toDense_normalize_of_nonempty {arity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → DensePolynomial Rational) (nonempty : polynomial.terms ≠ []) :
    (polynomial.toDense coordinates).normalize = polynomial.toDense coordinates := by
  cases original : polynomial.terms with
  | nil => exact False.elim (nonempty original)
  | cons first remaining =>
    change (termsDense coordinates polynomial.terms).normalize = termsDense coordinates polynomial.terms
    rewrite [original]
    exact DensePolynomial.normalize_add _ _

namespace Kronecker

open Purelib.Polynomial.Dense.Leading (DegreeBelow LeadingTerm)
open Purelib.Data.Rat.Fraction.Order

/-- The parameter exponent for each original coordinate, from highest to lowest power of the base. -/
private def order (base : Nat) : (arity : Nat) → Fin arity → Nat
  | 0 => Fin.elim0
  | arity + 1 => Fin.cases (base ^ arity) (order base arity)

/-- Every original coordinate uses a positive parameter power. -/
private theorem order_positive (base : Nat) (positive : 0 < base) (arity : Nat) :
    ∀ index, 0 < order base arity index := by
  induction arity with
  | zero =>
    intro index
    exact Fin.elim0 index
  | succ arity ih =>
    exact Fin.cases (motive := fun index => 0 < order base (arity + 1) index) (Nat.pow_pos positive) ih

/-- The exponent after encoding a monomial in the finite positional base. -/
private def code (base : Nat) : {arity : Nat} → Monomial arity → Nat
  | 0, .nil => 0
  | arity + 1, .cons exponent tail => exponent * base ^ arity + code base tail

/-- The displayed digits fit the exact positional degree bound. -/
private theorem code_lt_power (base : Nat) : {arity : Nat} → (monomial : Monomial arity) →
    monomial.totalDegree < base → code base monomial < base ^ arity
  | 0, .nil, _ => Nat.zero_lt_succ 0
  | arity + 1, .cons head tail, degree => by
    change head + tail.totalDegree < base at degree
    have headLt := Nat.lt_of_le_of_lt (Nat.le_add_right head _) degree
    have tailLt := Nat.lt_of_le_of_lt (Nat.le_add_left tail.totalDegree head) degree
    calc
      _ < head * base ^ arity + base ^ arity :=
        Nat.add_lt_add_left (code_lt_power base tail tailLt) _
      _ = (head + 1) * base ^ arity := (Nat.succ_mul head _).symm
      _ ≤ base * base ^ arity := Nat.mul_le_mul_right _ headLt
      _ = _ := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Bounded monomial digits preserve the original strict lexicographic order in their degree codes. -/
private theorem code_lt_of_less (base : Nat) : {arity : Nat} → (first last : Monomial arity) →
    first.totalDegree < base → last.totalDegree < base → Monomial.Less first last →
    code base first < code base last
  | 0, .nil, .nil, _, _, impossible => impossible.elim
  | arity + 1, .cons first left, .cons last right, firstDegree, lastDegree, ordered => by
    change first + left.totalDegree < base at firstDegree
    change last + right.totalDegree < base at lastDegree
    have leftLt := Nat.lt_of_le_of_lt (Nat.le_add_left left.totalDegree first) firstDegree
    have rightLt := Nat.lt_of_le_of_lt (Nat.le_add_left right.totalDegree last) lastDegree
    cases ordered with
    | inl head =>
      calc
        _ < first * base ^ arity + base ^ arity :=
          Nat.add_lt_add_left (code_lt_power base left leftLt) _
        _ = (first + 1) * base ^ arity := (Nat.succ_mul first _).symm
        _ ≤ last * base ^ arity := Nat.mul_le_mul_right _ head
        _ ≤ _ := Nat.le_add_right _ _
    | inr tail =>
      obtain ⟨same, lower⟩ := tail
      subst last
      exact Nat.add_lt_add_left (code_lt_of_less base left right leftLt rightLt lower) _

/-- Multiplications by one monic coordinate add its displayed power degree to the retained head. -/
private theorem multiplyCoordinate_leading {coordinate : DensePolynomial Rational} {weight : Nat}
    (lead : LeadingTerm coordinate weight 1) : (exponent : Nat) → {p : DensePolynomial Rational} →
    {degree : Nat} → {coefficient : Rational} → LeadingTerm p degree coefficient →
    LeadingTerm (multiplyCoordinate coordinate exponent p) (degree + exponent * weight) coefficient
  | 0, p, degree, coefficient, retained => by
    change LeadingTerm p (degree + 0 * weight) coefficient
    rw [Nat.zero_mul, Nat.add_zero]
    exact retained
  | exponent + 1, p, degree, coefficient, retained => by
    have multiplied := retained.mul lead
    rw [mul_one] at multiplied
    have next := multiplyCoordinate_leading lead exponent multiplied
    change LeadingTerm (multiplyCoordinate coordinate exponent (p * coordinate))
      (degree + (exponent + 1) * weight) coefficient
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm degree]
    exact next

/-- Substitute monic coordinates of the positional degrees into a monomial. -/
private theorem monomialDense_leading (base : Nat) : {arity : Nat} → (monomial : Monomial arity) →
    (coordinates : Fin arity → DensePolynomial Rational) →
    (leading : ∀ index, LeadingTerm (coordinates index) (order base arity index) 1) →
    LeadingTerm (monomialDense monomial coordinates) (code base monomial) 1
  | 0, .nil, _, _ => LeadingTerm.constant (show (1 : Rational) ≠ 0 by decide +kernel)
  | arity + 1, .cons head tail, coordinates, leading => by
    let rest := fun index : Fin arity => coordinates index.succ
    have suffix := monomialDense_leading base tail rest (fun index => leading index.succ)
    have current : LeadingTerm (coordinates 0) (base ^ arity) 1 := leading 0
    change LeadingTerm (multiplyCoordinate (coordinates 0) head (monomialDense tail rest))
      (head * base ^ arity + code base tail) 1
    exact LeadingTerm.of_equal rfl (Nat.add_comm _ _) rfl (multiplyCoordinate_leading current head suffix)

/-- Every member of an original ordered tail is above its original head. -/
private theorem above_of_mem {arity : Nat} {lower : Monomial arity} {terms : List (Term Rational arity)}
    (above : Terms.Above lower terms) {member : Term Rational arity} (occurs : member ∈ terms) :
    Monomial.Less lower member.monomial := by
  induction terms with
  | nil => cases occurs
  | cons head tail ih =>
    cases occurs with
    | head => exact above.1
    | tail _ occurs => exact ih above.2 occurs

/-- The greatest original term retains its nonzero leading coefficient after dense substitution. -/
private theorem termsDense_leading (base : Nat) {arity : Nat} (coordinates : Fin arity → DensePolynomial Rational)
    (leading : ∀ index, LeadingTerm (coordinates index) (order base arity index) 1)
    (terms : List (Term Rational arity)) (canonical : Terms.Canonical terms) (nonempty : terms ≠ [])
    (degree : ∀ term ∈ terms, term.monomial.totalDegree < base) :
    ∃ term ∈ terms, LeadingTerm (termsDense coordinates terms) (code base term.monomial) term.coefficient := by
  induction terms with
  | nil => exact (nonempty rfl).elim
  | cons head tail ih =>
    let headPoly := DensePolynomial.scale head.coefficient (monomialDense head.monomial coordinates)
    have headLeading : LeadingTerm headPoly (code base head.monomial) head.coefficient := by
      have scaled := (monomialDense_leading base head.monomial coordinates leading).scale canonical.1
      rw [mul_one] at scaled
      exact scaled
    cases tail with
    | nil =>
      refine ⟨head, .head _, ?_⟩
      change LeadingTerm (headPoly + DensePolynomial.constant 0) (code base head.monomial) head.coefficient
      have same : headPoly + DensePolynomial.constant 0 = headPoly :=
        (DensePolynomial.add_constant_zero headPoly).trans headLeading.normalized
      exact LeadingTerm.of_equal same rfl rfl headLeading
    | cons first remaining =>
      have suffixNonempty : first :: remaining ≠ [] := List.cons_ne_nil _ _
      obtain ⟨term, member, suffixLeading⟩ := ih canonical.2.2 suffixNonempty
        (fun item occurs => degree item (.tail _ occurs))
      have ordered := code_lt_of_less base head.monomial term.monomial (degree head (.head _))
        (degree term (.tail _ member)) (above_of_mem canonical.2.1 member)
      have below := DegreeBelow.ofNatDegreeLt headLeading.nonzero headLeading.normalized
        (headLeading.degree_eq.trans_lt ordered)
      exact ⟨term, .tail _ member, suffixLeading.belowAdd below⟩

/-- Each original coordinate is translated by a positive monomial in one common parameter. -/
def coordinate (offset : Rational) (exponent : Nat) : DensePolynomial Rational :=
  DensePolynomial.shift exponent (DensePolynomial.constant 1) + DensePolynomial.constant offset

/-- A translated positive power retains its original monic leading degree. -/
private theorem coordinate_leading (offset : Rational) (exponent : Nat) (positive : 0 < exponent) :
    LeadingTerm (coordinate offset exponent) exponent 1 := by
  have shifted := LeadingTerm.shift exponent (LeadingTerm.constant (show (1 : Rational) ≠ 0 by decide +kernel))
  have retained : LeadingTerm
      (DensePolynomial.shift exponent (DensePolynomial.constant (1 : Rational))) exponent 1 := by
    rw [Nat.zero_add] at shifted
    exact shifted
  by_cases zero : offset = 0
  · subst offset
    have same : coordinate 0 exponent = DensePolynomial.shift exponent (DensePolynomial.constant (1 : Rational)) :=
      (DensePolynomial.add_constant_zero _).trans retained.normalized
    exact LeadingTerm.of_equal same rfl rfl retained
  · have low := LeadingTerm.constant zero
    exact retained.addBelow (DegreeBelow.ofNatDegreeLt low.nonzero low.normalized (low.degree_eq.trans_lt positive))

/-- Read the original finite equation on a common one-parameter translation curve.

The original maximum total degree plus one supplies the positional base.
Each original coordinate is perturbed by a different power of the same
rational parameter.
-/
def translated {arity : Nat} (polynomial : Sparse Rational arity) (offset : Fin arity → Rational) :
    DensePolynomial Rational :=
  let base := polynomial.totalDegree + 1
  polynomial.toDense (fun index => coordinate (offset index) (order base arity index))

/-- Read the displacement of each original coordinate at the shared perturbation parameter. -/
def displacement {arity : Nat} (polynomial : Sparse Rational arity) (time : Rational)
    (index : Fin arity) : Rational :=
  time ^ order (polynomial.totalDegree + 1) arity index

/-- Each translation is positive at a positive common parameter. -/
theorem displacement_pos {arity : Nat} (polynomial : Sparse Rational arity) (axis : Fin arity)
    {time : Rational} (positive : 0 < time) : 0 < displacement polynomial time axis :=
  Arithmetic.pow_pos_direct positive _

/-- Each translation is at most the common parameter when it lies in the closed unit interval. -/
theorem displacement_le {arity : Nat} (polynomial : Sparse Rational arity) (axis : Fin arity)
    {time : Rational} (nonnegative : 0 ≤ time) (beforeOne : time ≤ 1) :
    displacement polynomial time axis ≤ time := by
  unfold displacement
  have positive := order_positive (polynomial.totalDegree + 1) (Nat.zero_lt_succ _) arity axis
  cases chosen : order (polynomial.totalDegree + 1) arity axis with
  | zero =>
    rw [chosen] at positive
    exact (Nat.lt_irrefl _ positive).elim
  | succ exponent =>
    rw [pow_succ]
    have bounded := (Arithmetic.pow_le_pow_direct nonnegative beforeOne exponent).trans_eq (one_pow _)
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct bounded nonnegative).trans_eq (one_mul _)

/-- The restriction reads the same original sparse polynomial at the translated coordinates. -/
theorem translated_eval {arity : Nat} (polynomial : Sparse Rational arity)
    (offset : Fin arity → Rational) (time : Rational) :
    (translated polynomial offset).eval time =
      polynomial.eval (fun index => offset index + displacement polynomial time index) := by
  rw [translated, toDense_eval]
  apply polynomial.eval_congr
  intro index
  rw [coordinate, DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_constant,
    DensePolynomial.eval_constant, one_mul, displacement]
  exact add_comm _ _

/-- Every translated restriction of a nonzero sparse polynomial is nonzero.

The positional encoding strictly orders the original finite monomials,
so the greatest original coefficient is still the leading coefficient.
Offsets do not change any of these leading terms.
-/
theorem translated_nonzero {arity : Nat} (polynomial : Sparse Rational arity)
    (offset : Fin arity → Rational) (nonempty : polynomial.terms ≠ []) :
    (translated polynomial offset).isZero = false := by
  let base := polynomial.totalDegree + 1
  let coordinates := fun index : Fin arity => coordinate (offset index) (order base arity index)
  obtain ⟨_, _, leading⟩ := termsDense_leading base coordinates
    (fun index => coordinate_leading (offset index) (order base arity index)
      (order_positive base (Nat.zero_lt_succ _) arity index))
    polynomial.terms polynomial.canonical nonempty
    (fun term member => Nat.lt_succ_of_le (Terms.totalDegree_member polynomial.terms term member))
  exact leading.nonzero

end Kronecker

open Purelib.Data.Rat

/-- The retained singleton constant table has zero formal dense variation. -/
private theorem constant_derivative (value point : Rational) :
    (Dense.Derivative.derivative (DensePolynomial.constant value)).eval point = 0 := by
  rewrite [Dense.Derivative.eval_derivative, DensePolynomial.constant_coeffs]
  change (0 : Rational) * point + 0 = 0
  ring1

/-- One scalar product step preserves the retained power derivative. -/
private theorem coordinateJetStep (value variation accumulated accumulatedVariation amount power : Rational) :
    (accumulatedVariation * value + accumulated * variation) * (power * value) +
      (accumulated * value) * ((amount + 1) * power * variation) =
      accumulatedVariation * (power * value * value) +
        accumulated * ((amount + 1 + 1) * (power * value) * variation) := by ring1

/-- The finite original coordinate multiplication differentiates its actual accumulator and power. -/
private theorem multiplyCoordinate_derivative (coordinate : DensePolynomial Rational) (point : Rational) :
    ∀ exponent accumulated,
      (Dense.Derivative.derivative (multiplyCoordinate coordinate exponent accumulated)).eval point =
        (Dense.Derivative.derivative accumulated).eval point * coordinate.eval point ^ exponent +
          accumulated.eval point * ((exponent : Rational) * coordinate.eval point ^ (exponent - 1) *
            (Dense.Derivative.derivative coordinate).eval point) := by
  intro exponent
  induction exponent with
  | zero =>
      intro accumulated
      dsimp only [multiplyCoordinate]
      rewrite [pow_zero]
      change _ = _ * 1 + _ * ((0 : Rational) * _ * _)
      ring1
  | succ exponent induction =>
      intro accumulated
      dsimp only [multiplyCoordinate]
      rewrite [induction, Dense.Derivative.eval_derivative_mul, DensePolynomial.eval_mul]
      cases exponent with
      | zero =>
          change _ * _ ^ 0 + _ * ((0 : Rational) * _ ^ (0 - 1) * _) =
            _ * _ ^ 1 + _ * ((1 : Rational) * _ ^ 0 * _)
          rewrite [pow_zero, pow_one]
          ring1
      | succ exponent =>
          rewrite [Nat.add_sub_cancel, Nat.add_sub_cancel, Fraction.Cast.natCast_add_direct,
            Fraction.Cast.natCast_add_direct, Nat.cast_one, pow_succ, pow_succ]
          exact coordinateJetStep _ _ _ _ _ _

/-- The monomial substitution differentiates along every original retained coordinate. -/
private theorem monomialDense_derivative {arity : Nat} (monomial : Monomial arity)
    (coordinates : Fin arity → DensePolynomial Rational) (point : Rational) :
    (Dense.Derivative.derivative (monomialDense monomial coordinates)).eval point =
      sumFin (fun direction =>
        let lowered := monomial.lowerExponent direction
        (lowered.1 : Rational) * lowered.2.eval (fun index => (coordinates index).eval point) *
          (Dense.Derivative.derivative (coordinates direction)).eval point) := by
  induction monomial with
  | nil => exact constant_derivative 1 point
  | @cons arity exponent tail ih =>
    let head := coordinates 0
    let rest := fun index : Fin arity => coordinates index.succ
    let atHead := head.eval point
    let atTail := tail.eval (fun index => (rest index).eval point)
    let slope := fun index : Fin arity => (Dense.Derivative.derivative (rest index)).eval point
    let directionValues := fun direction : Fin arity =>
      let lowered := tail.lowerExponent direction
      (lowered.1 : Rational) * lowered.2.eval (fun index => (rest index).eval point) * slope direction
    rw [sumFin_succ]
    have sameTail :
        sumFin (fun direction : Fin arity =>
          let lowered := (Monomial.cons exponent tail).lowerExponent direction.succ
          (lowered.1 : Rational) * lowered.2.eval (fun index => (coordinates index).eval point) *
            (Dense.Derivative.derivative (coordinates direction.succ)).eval point) =
          atHead ^ exponent * sumFin directionValues := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro direction
      let lowered := tail.lowerExponent direction
      change (lowered.1 : Rational) *
          (atHead ^ exponent * lowered.2.eval (fun index => (rest index).eval point)) * slope direction =
        atHead ^ exponent * ((lowered.1 : Rational) *
          lowered.2.eval (fun index => (rest index).eval point) * slope direction)
      ring1
    rw [sameTail]
    change (Dense.Derivative.derivative (multiplyCoordinate head exponent (monomialDense tail rest))).eval point =
      (exponent : Rational) * (atHead ^ (exponent - 1) * atTail) *
        (Dense.Derivative.derivative head).eval point + atHead ^ exponent * sumFin directionValues
    rw [multiplyCoordinate_derivative, monomialDense_eval, ih rest]
    change sumFin directionValues * atHead ^ exponent +
      atTail * ((exponent : Rational) * atHead ^ (exponent - 1) * (Dense.Derivative.derivative head).eval point) = _
    ring1

/-- A retained term scales every one of its exact formal coordinate contributions. -/
private theorem termDense_derivative {arity : Nat} (term : Term Rational arity)
    (coordinates : Fin arity → DensePolynomial Rational) (point : Rational) :
    (Dense.Derivative.derivative
      (DensePolynomial.scale term.coefficient (monomialDense term.monomial coordinates))).eval point =
      sumFin (fun direction => (term.coordinateDerivative direction).eval
        (fun index => (coordinates index).eval point) *
          (Dense.Derivative.derivative (coordinates direction)).eval point) := by
  rw [Dense.Derivative.eval_derivative_scale, monomialDense_derivative, ← sumFin_mul_left]
  apply sumFin_congr
  intro direction
  let lowered := term.monomial.lowerExponent direction
  let coordinate := fun index => (coordinates index).eval point
  change term.coefficient * ((lowered.1 : Rational) * lowered.2.eval coordinate *
      (Dense.Derivative.derivative (coordinates direction)).eval point) =
    (term.coefficient * (lowered.1 : Rational)) * lowered.2.eval coordinate *
      (Dense.Derivative.derivative (coordinates direction)).eval point
  ring1

/-- The original dense term fold distributes the exact coordinate derivatives over the same ordered source terms. -/
private theorem termsDense_derivative {arity : Nat} (terms : List (Term Rational arity))
    (coordinates : Fin arity → DensePolynomial Rational) (point : Rational) :
    (Dense.Derivative.derivative (termsDense coordinates terms)).eval point =
      sumFin (fun direction => Terms.eval (fun index => (coordinates index).eval point)
        (terms.map (Term.coordinateDerivative direction)) *
          (Dense.Derivative.derivative (coordinates direction)).eval point) := by
  induction terms with
  | nil =>
    change (Dense.Derivative.derivative (DensePolynomial.constant (0 : Rational))).eval point =
      sumFin (fun direction => (0 : Rational) * (Dense.Derivative.derivative (coordinates direction)).eval point)
    rw [constant_derivative]
    exact (sumFin_congr (fun _ => zero_mul _)).trans sumFin_zero |>.symm
  | cons first last previous =>
    dsimp only [termsDense]
    rw [Dense.Derivative.eval_derivative_add, termDense_derivative, previous, ← sumFin_add]
    apply sumFin_congr
    intro direction
    let values := fun index => (coordinates index).eval point
    let slope := (Dense.Derivative.derivative (coordinates direction)).eval point
    change (first.coordinateDerivative direction).eval values * slope +
      Terms.eval values (last.map (Term.coordinateDerivative direction)) * slope =
      ((first.coordinateDerivative direction).eval values +
        Terms.eval values (last.map (Term.coordinateDerivative direction))) * slope
    ring1

/-- The derivative of a dense substitution is the finite chain-rule sum over the original coordinate derivatives.

The actual derivative follows the same term and monomial operations as
the dense restriction. The argument uses the original finite coordinate
indices, including the empty coordinate family.
-/
public theorem toDense_derivative_sum {arity : Nat} (polynomial : Sparse Rational arity)
    (coordinates : Fin arity → DensePolynomial Rational) (point : Rational) :
    (Dense.Derivative.derivative (polynomial.toDense coordinates)).eval point =
      sumFin (fun direction => (polynomial.coordinateDerivative direction).eval
        (fun index => (coordinates index).eval point) *
          (Dense.Derivative.derivative (coordinates direction)).eval point) := by
  refine (termsDense_derivative polynomial.terms coordinates point).trans (sumFin_congr fun direction => ?_)
  rw [eval_coordinateDerivative]

/-- The same dense substitution has the genuine formal chain derivative of its two supplied coordinate tables. -/
public theorem toDense_derivative (polynomial : Sparse Rational 2)
    (coordinates : Fin 2 → DensePolynomial Rational) (point : Rational) :
    (Dense.Derivative.derivative (polynomial.toDense coordinates)).eval point =
      (polynomial.derivative 0).eval (fun index => (coordinates index).eval point) *
          (Dense.Derivative.derivative (coordinates 0)).eval point +
        (polynomial.derivative 1).eval (fun index => (coordinates index).eval point) *
          (Dense.Derivative.derivative (coordinates 1)).eval point := by
  rw [toDense_derivative_sum, sumFin_succ, sumFin_succ]
  have empty (rates : Fin 0 → Rational) : sumFin rates = 0 := rfl
  rw [empty, add_zero]
  change _ + ((polynomial.coordinateDerivative (1 : Fin 2)).eval _ * _) = _
  rw [coordinateDerivative_plane, coordinateDerivative_plane,
    show (0 : Fin 1).succ = (1 : Fin 2) by decide +kernel]

/-- Substitute the actual affine line into the original sparse polynomial. -/
public def restrictLine {arity : Nat} (polynomial : Sparse Rational arity) (base direction : Fin arity → Rational) :
    DensePolynomial Rational :=
  polynomial.toDense (fun axis => ⟨[direction axis, base axis]⟩)

/-- The original affine restriction reads the original polynomial at the displayed affine point. -/
public theorem restrictLine_eval {arity : Nat} (polynomial : Sparse Rational arity)
    (base direction : Fin arity → Rational) (time : Rational) :
    (polynomial.restrictLine base direction).eval time =
      polynomial.eval (fun axis => base axis + time * direction axis) := by
  unfold restrictLine
  rw [toDense_eval]
  apply polynomial.eval_congr
  intro axis
  change (0 * time + direction axis) * time + base axis = base axis + time * direction axis
  ring1

/-- The actual affine restriction has the directional derivative of the original sparse polynomial. -/
public theorem restrictLine_derivative {arity : Nat} (polynomial : Sparse Rational arity)
    (base direction : Fin arity → Rational) (time : Rational) :
    (Dense.Derivative.derivative (polynomial.restrictLine base direction)).eval time =
      sumFin (fun axis =>
        (polynomial.coordinateDerivative axis).eval (fun slot => base slot + time * direction slot) *
          direction axis) := by
  let coordinate := fun axis : Fin arity => (⟨[direction axis, base axis]⟩ : DensePolynomial Rational)
  unfold restrictLine
  rw [toDense_derivative_sum]
  apply sumFin_congr
  intro axis
  have value : ∀ slot, (coordinate slot).eval time = base slot + time * direction slot := by
    intro slot
    change (0 * time + direction slot) * time + base slot = base slot + time * direction slot
    ring1
  have slope : (Dense.Derivative.derivative (coordinate axis)).eval time = direction axis := by
    rw [Dense.Derivative.eval_derivative]
    change (0 * time + 0) * time + (0 * time + direction axis) = direction axis
    ring1
  exact congrArg₂ (· * ·) ((polynomial.coordinateDerivative axis).eval_congr _ _ value) slope

end Purelib.Polynomial.Multivariate.Sparse
