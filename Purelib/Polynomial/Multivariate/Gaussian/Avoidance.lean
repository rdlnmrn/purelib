module

public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Gaussian multivariate box avoidance and univariate specialization

Any nonzero canonical sparse Gaussian-rational polynomial evaluates nonzero at
an explicitly constructed Gaussian-rational point strictly inside any supplied
product of proper rational boxes. Specializing the tail variables yields a
dense univariate Gaussian polynomial whose evaluation matches the original
sparse evaluation.
-/

public section

namespace Purelib.Polynomial.Multivariate.Gaussian.Avoidance

open Purelib.Data.Gaussian.Basic renaming Canonical -> Coefficient
open Purelib.Data.Gaussian.Basic (point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_lt_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Multivariate

/-- Read the exponent of variable `0` from a nonempty-arity monomial. -/
@[expose] def headExp {arity : Nat} : Monomial (arity + 1) → Nat
  | .cons e _ => e

/-- Drop variable `0` from a nonempty-arity monomial. -/
@[expose] def tailMonomial {arity : Nat} : Monomial (arity + 1) → Monomial arity
  | .cons _ tail => tail

/-- Maximum exponent of variable `0` appearing in a finite term list. -/
@[expose] def maxHeadExp {arity : Nat} : List (Term Coefficient (arity + 1)) → Nat
  | [] => 0
  | first :: remaining =>
      let restMax := maxHeadExp remaining
      if headExp first.monomial ≤ restMax then restMax else headExp first.monomial

/-- Every term in a list has head exponent bounded by `maxHeadExp`. -/
theorem headExp_le_maxHeadExp {arity : Nat} :
    (terms : List (Term Coefficient (arity + 1))) → ∀ term ∈ terms,
      headExp term.monomial ≤ maxHeadExp terms
  | [], _, mem => nomatch mem
  | first :: remaining, term, mem => by
      change headExp term.monomial ≤
        if headExp first.monomial ≤ maxHeadExp remaining then maxHeadExp remaining else headExp first.monomial
      by_cases h : headExp first.monomial ≤ maxHeadExp remaining
      · rw [ite_eq_left h]
        cases mem with
        | head => exact h
        | tail _ hm => exact headExp_le_maxHeadExp remaining term hm
      · rw [ite_eq_right h]
        cases mem with
        | head => exact Nat.le_refl _
        | tail _ hm =>
            have restBound := headExp_le_maxHeadExp remaining term hm
            omega0

/-- A nonempty term list contains a term attaining `maxHeadExp`. -/
theorem exists_mem_maxHeadExp {arity : Nat} :
    (terms : List (Term Coefficient (arity + 1))) → terms ≠ [] →
      ∃ term ∈ terms, headExp term.monomial = maxHeadExp terms
  | [], h => False.elim (h rfl)
  | [first], _ => by
      refine ⟨first, .head _, ?_⟩
      change headExp first.monomial = if headExp first.monomial ≤ 0 then 0 else headExp first.monomial
      by_cases h : headExp first.monomial ≤ 0
      · rw [ite_eq_left h]; omega0
      · rw [ite_eq_right h]
  | first :: second :: remaining, _ => by
      obtain ⟨tailTerm, tailMem, tailEq⟩ :=
        exists_mem_maxHeadExp (second :: remaining) (fun h => nomatch h)
      by_cases h : headExp first.monomial ≤ maxHeadExp (second :: remaining)
      · refine ⟨tailTerm, .tail _ tailMem, ?_⟩
        change headExp tailTerm.monomial =
          if headExp first.monomial ≤ maxHeadExp (second :: remaining)
          then maxHeadExp (second :: remaining) else headExp first.monomial
        rw [ite_eq_left h]
        exact tailEq
      · refine ⟨first, .head _, ?_⟩
        change headExp first.monomial =
          if headExp first.monomial ≤ maxHeadExp (second :: remaining)
          then maxHeadExp (second :: remaining) else headExp first.monomial
        rw [ite_eq_right h]

/-- Extract all terms with head exponent `k`, dropping variable `0`. -/
@[expose] def sliceTerms {arity : Nat} (k : Nat) :
    List (Term Coefficient (arity + 1)) → List (Term Coefficient arity)
  | [] => []
  | first :: remaining =>
      if headExp first.monomial = k then
        ⟨tailMonomial first.monomial, first.coefficient⟩ :: sliceTerms k remaining
      else
        sliceTerms k remaining

/-- Slicing preserves an `Above` lower bound on tail monomials for matching head exponents. -/
private theorem sliceTerms_above {arity : Nat} (k : Nat) (lower : Monomial arity) :
    (terms : List (Term Coefficient (arity + 1))) →
    Terms.Above (.cons k lower) terms → Terms.Above lower (sliceTerms k terms)
  | [], _ => True.intro
  | first :: remaining, above => by
      unfold sliceTerms
      split
      · rename_i eqK
        cases hm : first.monomial with
        | cons e tail =>
            rw [hm] at eqK
            change e = k at eqK
            subst e
            have h1 := above.1
            rw [hm] at h1
            have tailLess : Monomial.Less lower tail := by
              cases h1 with
              | inl lt => exact False.elim (Nat.lt_irrefl _ lt)
              | inr eqAnd => exact eqAnd.2
            exact ⟨tailLess, sliceTerms_above k lower remaining above.2⟩
      · exact sliceTerms_above k lower remaining above.2

/-- Slicing a canonical term list produces a canonical term list in the tail variables. -/
theorem sliceTerms_canonical {arity : Nat} (k : Nat) :
    (terms : List (Term Coefficient (arity + 1))) →
    Terms.Canonical terms → Terms.Canonical (sliceTerms k terms)
  | [], _ => True.intro
  | first :: remaining, canonical => by
      unfold sliceTerms
      split
      · rename_i eqK
        cases hm : first.monomial with
        | cons e tail =>
            rw [hm] at eqK
            change e = k at eqK
            subst e
            have above' : Terms.Above (.cons k tail) remaining := by
              rw [← hm]; exact canonical.2.1
            exact ⟨canonical.1, sliceTerms_above k tail remaining above',
              sliceTerms_canonical k remaining canonical.2.2⟩
      · exact sliceTerms_canonical k remaining canonical.2.2

/-- If a term in `terms` has head exponent `k`, its slice is nonempty. -/
theorem sliceTerms_ne_nil {arity : Nat} (k : Nat) :
    (terms : List (Term Coefficient (arity + 1))) →
    (∃ term ∈ terms, headExp term.monomial = k) → sliceTerms k terms ≠ []
  | [], ⟨_, mem, _⟩ => nomatch mem
  | first :: remaining, ⟨term, mem, eqK⟩ => by
      unfold sliceTerms
      split
      · exact fun h => nomatch h
      · rename_i neK
        cases mem with
        | head => exact False.elim (neK eqK)
        | tail _ tailMem => exact sliceTerms_ne_nil k remaining ⟨term, tailMem, eqK⟩

/-- Extract the coefficient polynomial of `x_0^k` as a canonical sparse polynomial in the tail variables. -/
@[expose] def headCoeff {arity : Nat} (p : Sparse Coefficient (arity + 1)) (k : Nat) :
    Sparse Coefficient arity :=
  ⟨sliceTerms k p.terms, sliceTerms_canonical k p.terms p.canonical⟩

/-- Prepend a head value onto a tail environment. -/
@[expose] def consEnv {arity : Nat} (z : Coefficient) (tail : Fin arity → Coefficient) :
    Fin (arity + 1) → Coefficient :=
  Fin.cases z tail

/-- Monomial evaluation at `consEnv z tail` splits out `z ^ e`. -/
theorem monomial_eval_consEnv {arity : Nat} (e : Nat) (m : Monomial arity)
    (z : Coefficient) (tail : Fin arity → Coefficient) :
    (Monomial.cons e m).eval (consEnv z tail) = z ^ e * m.eval tail := rfl

/-- Build descending dense coefficients `[f d, f (d - 1), ..., f 0]`. -/
@[expose] def descendingCoeffs (f : Nat → Coefficient) : Nat → List Coefficient
  | 0 => [f 0]
  | d + 1 => f (d + 1) :: descendingCoeffs f d

/-- Sum `∑_{k=0}^d f k * z^k` recursively. -/
@[expose] def powerSum (f : Nat → Coefficient) (z : Coefficient) : Nat → Coefficient
  | 0 => f 0
  | d + 1 => f (d + 1) * z ^ (d + 1) + powerSum f z d

/-- Evaluating descending coefficients with Horner accumulator matches `acc * z^(d+1) + powerSum f z d`. -/
private theorem evalCoeffsFrom_descendingCoeffs (f : Nat → Coefficient) (z : Coefficient) :
    (d : Nat) → (acc : Coefficient) →
    Purelib.Polynomial.Dense.Evaluation.evalCoeffsFrom z acc (descendingCoeffs f d) =
      acc * z ^ (d + 1) + powerSum f z d
  | 0, acc => by
      change acc * z + f 0 = acc * z ^ 1 + f 0
      ring1
  | d + 1, acc => by
      change Purelib.Polynomial.Dense.Evaluation.evalCoeffsFrom z (acc * z + f (d + 1))
        (descendingCoeffs f d) = _
      rw [evalCoeffsFrom_descendingCoeffs f z d (acc * z + f (d + 1))]
      change (acc * z + f (d + 1)) * z ^ (d + 1) + powerSum f z d =
        acc * z ^ (d + 2) + (f (d + 1) * z ^ (d + 1) + powerSum f z d)
      ring1

/-- Evaluating the dense polynomial built from `descendingCoeffs f d` equals `powerSum f z d`. -/
theorem eval_descendingCoeffs (f : Nat → Coefficient) (d : Nat) (z : Coefficient) :
    (DensePolynomial.mk (descendingCoeffs f d)).eval z = powerSum f z d := by
  change Purelib.Polynomial.Dense.Evaluation.evalCoeffsFrom z 0 (descendingCoeffs f d) = powerSum f z d
  rw [evalCoeffsFrom_descendingCoeffs f z d 0, zero_mul, zero_add]

/-- `powerSum` distributes over pointwise addition of coefficient functions. -/
private theorem powerSum_add (f g : Nat → Coefficient) (z : Coefficient) :
    (d : Nat) → powerSum (fun k => f k + g k) z d = powerSum f z d + powerSum g z d
  | 0 => rfl
  | d + 1 => by
      change (f (d + 1) + g (d + 1)) * z ^ (d + 1) + powerSum (fun k => f k + g k) z d =
        (f (d + 1) * z ^ (d + 1) + powerSum f z d) + (g (d + 1) * z ^ (d + 1) + powerSum g z d)
      rw [powerSum_add f g z d]
      ring1

/-- `powerSum` of an indicator above the summation bound vanishes. -/
private theorem powerSum_indicator_zero (e : Nat) (c z : Coefficient) :
    (d : Nat) → d < e → powerSum (fun k => if e = k then c else 0) z d = 0
  | 0, h => by
      change (if e = 0 then c else 0) = 0
      exact ite_eq_right (by omega0)
  | d + 1, h => by
      change (if e = d + 1 then c else 0) * z ^ (d + 1) +
        powerSum (fun k => if e = k then c else 0) z d = 0
      rw [ite_eq_right (by omega0), zero_mul, zero_add]
      exact powerSum_indicator_zero e c z d (by omega0)

/-- `powerSum` of a single nonzero entry at `e ≤ d` equals `c * z ^ e`. -/
private theorem powerSum_indicator (e : Nat) (c z : Coefficient) :
    (d : Nat) → e ≤ d → powerSum (fun k => if e = k then c else 0) z d = c * z ^ e
  | 0, h => by
      have ez : e = 0 := Nat.eq_zero_of_le_zero h
      subst ez
      change (if (0 : Nat) = 0 then c else 0) = c * z ^ 0
      rw [ite_eq_left rfl, pow_zero, mul_one]
  | d + 1, h => by
      change (if e = d + 1 then c else 0) * z ^ (d + 1) +
        powerSum (fun k => if e = k then c else 0) z d = c * z ^ e
      by_cases eqTop : e = d + 1
      · subst eqTop
        rw [ite_eq_left rfl, powerSum_indicator_zero (d + 1) c z d (Nat.lt_succ_self d), add_zero]
      · have leD : e ≤ d := by omega0
        rw [ite_eq_right eqTop, zero_mul, zero_add]
        exact powerSum_indicator e c z d leD

/-- Evaluating `sliceTerms k (first :: remaining)` splits off `first`. -/
private theorem eval_sliceTerms_cons {arity : Nat} (k : Nat) (tail : Fin arity → Coefficient)
    (first : Term Coefficient (arity + 1)) (remaining : List (Term Coefficient (arity + 1))) :
    Terms.eval tail (sliceTerms k (first :: remaining)) =
      (if headExp first.monomial = k then
        first.coefficient * (tailMonomial first.monomial).eval tail else 0) +
      Terms.eval tail (sliceTerms k remaining) := by
  by_cases eqK : headExp first.monomial = k
  · change Terms.eval tail (if headExp first.monomial = k then
      ⟨tailMonomial first.monomial, first.coefficient⟩ :: sliceTerms k remaining
      else sliceTerms k remaining) = _
    rw [ite_eq_left eqK, ite_eq_left eqK]
    rfl
  · change Terms.eval tail (if headExp first.monomial = k then
      ⟨tailMonomial first.monomial, first.coefficient⟩ :: sliceTerms k remaining
      else sliceTerms k remaining) = _
    rw [ite_eq_right eqK, ite_eq_right eqK, zero_add]

/-- Summing sliced evaluations over `k = 0 .. d` recovers `Terms.eval (consEnv z tail)`. -/
private theorem powerSum_sliceTerms {arity : Nat} (tail : Fin arity → Coefficient) (z : Coefficient) (d : Nat) :
    (terms : List (Term Coefficient (arity + 1))) →
    (∀ term ∈ terms, headExp term.monomial ≤ d) →
    powerSum (fun k => Terms.eval tail (sliceTerms k terms)) z d =
      Terms.eval (consEnv z tail) terms
  | [], _ => by
      induction d with
      | zero => rfl
      | succ d ih =>
          change 0 * z ^ (d + 1) + powerSum (fun _ => (0 : Coefficient)) z d = 0
          rw [zero_mul, zero_add]
          exact ih (fun _ mem => nomatch mem)
  | first :: remaining, bound => by
      have congrSum : ∀ n, powerSum (fun k => Terms.eval tail (sliceTerms k (first :: remaining))) z n =
          powerSum (fun k => (if headExp first.monomial = k then
              first.coefficient * (tailMonomial first.monomial).eval tail else 0) +
            Terms.eval tail (sliceTerms k remaining)) z n := by
        intro n
        induction n with
        | zero => exact eval_sliceTerms_cons 0 tail first remaining
        | succ n ihn =>
            change Terms.eval tail (sliceTerms (n + 1) (first :: remaining)) * z ^ (n + 1) + _ = _
            rw [eval_sliceTerms_cons (n + 1) tail first remaining, ihn]; rfl
      rw [congrSum d, powerSum_add,
        powerSum_indicator (headExp first.monomial)
          (first.coefficient * (tailMonomial first.monomial).eval tail) z d (bound first (.head _)),
        powerSum_sliceTerms tail z d remaining (fun t ht => bound t (.tail _ ht))]
      cases hm : first.monomial with
      | cons e tailM =>
          have hTerm : first.eval (consEnv z tail) = first.coefficient * tailM.eval tail * z ^ e := by
            unfold Term.eval
            rw [hm, monomial_eval_consEnv]
            ring1
          change first.coefficient * (tailMonomial (Monomial.cons e tailM)).eval tail *
              z ^ headExp (Monomial.cons e tailM) + Terms.eval (consEnv z tail) remaining =
            first.eval (consEnv z tail) + Terms.eval (consEnv z tail) remaining
          rw [hTerm]
          rfl

/-- Specialize variables `1 .. arity` of a sparse polynomial to obtain a dense univariate polynomial. -/
@[expose] def specializeTail {arity : Nat} (p : Sparse Coefficient (arity + 1))
    (tail : Fin arity → Coefficient) : CoefficientPolynomial :=
  DensePolynomial.mk (descendingCoeffs (fun k => (headCoeff p k).eval tail) (maxHeadExp p.terms))

/-- Evaluating the specialized dense polynomial equals evaluating the original sparse polynomial. -/
theorem eval_specializeTail {arity : Nat} (p : Sparse Coefficient (arity + 1))
    (tail : Fin arity → Coefficient) (z : Coefficient) :
    (specializeTail p tail).eval z = p.eval (consEnv z tail) := by
  unfold specializeTail
  rw [eval_descendingCoeffs]
  exact powerSum_sliceTerms tail z (maxHeadExp p.terms) p.terms (headExp_le_maxHeadExp p.terms)

/-- Convert a univariate canonical sparse Gaussian polynomial to a dense Gaussian polynomial. -/
@[expose] def toDense (p : Sparse Coefficient 1) : CoefficientPolynomial :=
  specializeTail p Fin.elim0

/-- Converting a univariate sparse polynomial to dense form preserves evaluation. -/
theorem eval_toDense (p : Sparse Coefficient 1) (z : Coefficient) :
    (toDense p).eval z = p.eval (fun _ => z) := by
  have h := eval_specializeTail p Fin.elim0 z
  refine h.trans (p.eval_congr _ _ ?_)
  intro idx
  exact Fin.cases rfl (fun i => Fin.elim0 i) idx

/-- Length of `descendingCoeffs f d` is `d + 1`. -/
private theorem descendingCoeffs_length (f : Nat → Coefficient) :
    (d : Nat) → (descendingCoeffs f d).length = d + 1
  | 0 => rfl
  | d + 1 => congrArg Nat.succ (descendingCoeffs_length f d)

/-- Leading element of `descendingCoeffs f d` is `f d`. -/
private theorem descendingCoeffs_cons (f : Nat → Coefficient) (d : Nat) :
    ∃ rest, descendingCoeffs f d = f d :: rest := by
  cases d with
  | zero => exact ⟨[], rfl⟩
  | succ m => exact ⟨descendingCoeffs f m, rfl⟩

/-- When the leading tail-slice evaluates nonzero, `specializeTail` is nonzero with `degreeCount = d + 1`. -/
theorem specializeTail_degreeCount {arity : Nat} (p : Sparse Coefficient (arity + 1))
    (tail : Fin arity → Coefficient)
    (leadNe : (headCoeff p (maxHeadExp p.terms)).eval tail ≠ 0) :
    (specializeTail p tail).isZero = false ∧
      (specializeTail p tail).degreeCount = maxHeadExp p.terms + 1 := by
  set d := maxHeadExp p.terms
  set f := fun k => (headCoeff p k).eval tail
  obtain ⟨rest, headEq⟩ := descendingCoeffs_cons f d
  have normEq : (DensePolynomial.mk (descendingCoeffs f d)).normalize.coeffs = descendingCoeffs f d := by
    rw [DensePolynomial.normalize_coeffs, headEq,
      Purelib.Data.List.DropWhile.cons_of_false (fun value : Coefficient => decide (value = 0))
        (f d) rest (decide_eq_false leadNe)]
  constructor
  · change (DensePolynomial.mk (descendingCoeffs f d)).normalize.coeffs.isEmpty = false
    rw [normEq, headEq]
    rfl
  · change (DensePolynomial.mk (descendingCoeffs f d)).normalize.coeffs.length = d + 1
    rw [normEq]
    exact descendingCoeffs_length f d

/-- Sample point `m` (out of `count`) strictly inside a proper box along its horizontal midline. -/
@[expose] def boxSamplePoint (box : Box) (count : Nat) (m : Nat) : Coefficient :=
  point (box.xLower + (((m + 1 : Nat) : Rational) / ((count + 2 : Nat) : Rational)) * (box.xUpper - box.xLower))
    ((box.yLower + box.yUpper) / 2)

/-- Every sample point with `m ≤ count` lies strictly inside a proper box. -/
theorem boxSamplePoint_strictContains (box : Box) (proper : box.Proper) (count m : Nat) (hm : m ≤ count) :
    box.StrictContains (boxSamplePoint box count m) := by
  have hxPos : 0 < box.xUpper - box.xLower := Arithmetic.sub_pos_direct proper.1
  have denomPos : (0 : Rational) < ((count + 2 : Nat) : Rational) := natCast_pos_direct (Nat.succ_pos _)
  have numPos : (0 : Rational) < ((m + 1 : Nat) : Rational) := natCast_pos_direct (Nat.succ_pos m)
  have numLt : ((m + 1 : Nat) : Rational) < ((count + 2 : Nat) : Rational) :=
    natCast_lt_direct (by omega0)
  have fracPos : (0 : Rational) < ((m + 1 : Nat) : Rational) / ((count + 2 : Nat) : Rational) :=
    Field.div_pos_direct numPos denomPos
  have fracLtOne : ((m + 1 : Nat) : Rational) / ((count + 2 : Nat) : Rational) < 1 :=
    (Field.div_lt_iff_pos denomPos).mpr (by rw [one_mul]; exact numLt)
  have twoPos : (0 : Rational) < 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · change box.xLower < box.xLower + _
    have stepPos : 0 < (((m + 1 : Nat) : Rational) / ((count + 2 : Nat) : Rational)) * (box.xUpper - box.xLower) :=
      Arithmetic.mul_pos_direct fracPos hxPos
    have h := Arithmetic.add_lt_add_left_direct stepPos box.xLower
    rwa [add_zero] at h
  · change box.xLower + (((m + 1 : Nat) : Rational) / ((count + 2 : Nat) : Rational)) * (box.xUpper - box.xLower) <
      box.xUpper
    have h1 : (((m + 1 : Nat) : Rational) / ((count + 2 : Nat) : Rational)) * (box.xUpper - box.xLower) <
        1 * (box.xUpper - box.xLower) :=
      Arithmetic.mul_lt_mul_of_pos_right_direct fracLtOne hxPos
    rw [one_mul] at h1
    have h2 := Arithmetic.add_lt_add_left_direct h1 box.xLower
    have eqU : box.xLower + (box.xUpper - box.xLower) = box.xUpper := by ring1
    rwa [eqU] at h2
  · change box.yLower < (box.yLower + box.yUpper) / 2
    apply (Field.lt_div_iff_pos twoPos).mpr
    have h : box.yLower + box.yLower < box.yLower + box.yUpper :=
      Arithmetic.add_lt_add_left_direct proper.2 box.yLower
    have eq2 : box.yLower * 2 = box.yLower + box.yLower := by ring1
    rwa [eq2]
  · change (box.yLower + box.yUpper) / 2 < box.yUpper
    apply (Field.div_lt_iff_pos twoPos).mpr
    have h : box.yLower + box.yUpper < box.yUpper + box.yUpper :=
      Arithmetic.add_lt_add_right_direct proper.2 box.yUpper
    have eq2 : box.yUpper * 2 = box.yUpper + box.yUpper := by ring1
    rwa [eq2]

/-- Strictly larger sample indices give strictly larger real coordinates in a proper box. -/
private theorem boxSamplePoint_re_lt (box : Box) (proper : box.Proper) (count a b : Nat) (hab : a < b) :
    (boxSamplePoint box count a).re < (boxSamplePoint box count b).re := by
  have hxPos : 0 < box.xUpper - box.xLower := Arithmetic.sub_pos_direct proper.1
  have denomPos : (0 : Rational) < ((count + 2 : Nat) : Rational) := natCast_pos_direct (Nat.succ_pos _)
  have numLt : ((a + 1 : Nat) : Rational) < ((b + 1 : Nat) : Rational) :=
    natCast_lt_direct (Nat.succ_lt_succ hab)
  have fracLt : ((a + 1 : Nat) : Rational) / ((count + 2 : Nat) : Rational) <
      ((b + 1 : Nat) : Rational) / ((count + 2 : Nat) : Rational) := by
    rw [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct,
      Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.mul_lt_mul_of_pos_right_direct numLt (Field.inv_pos_direct denomPos)
  exact Arithmetic.add_lt_add_left_direct (Arithmetic.mul_lt_mul_of_pos_right_direct fracLt hxPos) box.xLower

/-- Finite list of `k` sample points `[boxSamplePoint box count (k-1), ..., boxSamplePoint box count 0]`. -/
private def sampleList (box : Box) (count : Nat) : Nat → List Coefficient
  | 0 => []
  | k + 1 => boxSamplePoint box count k :: sampleList box count k

private theorem sampleList_length (box : Box) (count : Nat) :
    (k : Nat) → (sampleList box count k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (sampleList_length box count k)

private theorem sampleList_mem_lt (box : Box) (proper : box.Proper) (count : Nat) :
    (k : Nat) → ∀ z ∈ sampleList box count k, z.re < (boxSamplePoint box count k).re
  | 0, _, mem => nomatch mem
  | k + 1, z, mem => by
      cases mem with
      | head => exact boxSamplePoint_re_lt box proper count k (k + 1) (Nat.lt_succ_self k)
      | tail _ h =>
          exact (sampleList_mem_lt box proper count k z h).trans
            (boxSamplePoint_re_lt box proper count k (k + 1) (Nat.lt_succ_self k))

private theorem sampleList_nodup (box : Box) (proper : box.Proper) (count : Nat) :
    (k : Nat) → (sampleList box count k).Nodup
  | 0 => List.Pairwise.nil
  | k + 1 => by
      apply List.pairwise_cons.mpr
      refine ⟨?_, sampleList_nodup box proper count k⟩
      intro z mem eqZ
      have lt := sampleList_mem_lt box proper count k z mem
      rw [← eqZ] at lt
      exact lt_irrefl _ lt

private theorem sampleList_strictContains (box : Box) (proper : box.Proper) (count : Nat) :
    (k : Nat) → k ≤ count + 1 → ∀ z ∈ sampleList box count k, box.StrictContains z
  | 0, _, _, mem => nomatch mem
  | k + 1, hk, z, mem => by
      cases mem with
      | head => exact boxSamplePoint_strictContains box proper count k (Nat.le_of_succ_le_succ hk)
      | tail _ h => exact sampleList_strictContains box proper count k (Nat.le_of_succ_le hk) z h

/-- Extract the first element of a list where `q.eval z ≠ 0`, given that not all evaluate to `0`. -/
private def findNonroot (q : CoefficientPolynomial) :
    (points : List Coefficient) → (¬ ∀ z ∈ points, q.eval z = 0) →
      { z : Coefficient // z ∈ points ∧ q.eval z ≠ 0 }
  | [], notAll => False.elim (notAll (fun _ mem => nomatch mem))
  | head :: tail, notAll =>
      if h : q.eval head = 0 then
        let rest := findNonroot q tail (fun allTail => notAll (fun z mem => by
          cases mem with
          | head => exact h
          | tail _ tm => exact allTail z tm))
        ⟨rest.val, .tail _ rest.property.1, rest.property.2⟩
      else
        ⟨head, .head _, h⟩

/-- Any nonzero univariate dense Gaussian polynomial avoids zero inside any proper rational box. -/
def avoidBoxUnivariate (q : CoefficientPolynomial) (nonzero : q.isZero = false)
    (box : Box) (proper : box.Proper) :
    { z : Coefficient // box.StrictContains z ∧ q.eval z ≠ 0 } := by
  let d := q.degreeCount
  let pts := sampleList box d d
  have notAll : ¬ ∀ z ∈ pts, q.eval z = 0 := by
    intro allZero
    have bound := Purelib.Polynomial.Dense.RootBound.Extensionality.nodup_zeros_length_lt_degreeCount
      q nonzero pts (sampleList_nodup box proper d d) allZero
    rw [sampleList_length] at bound
    exact Nat.lt_irrefl d bound
  let found := findNonroot q pts notAll
  exact ⟨found.val,
    sampleList_strictContains box proper d d (Nat.le_succ d) found.val found.property.1,
    found.property.2⟩

/-- Any nonzero canonical sparse polynomial has a nonempty term list. -/
theorem terms_ne_nil_of_ne_zero {arity : Nat} {p : Sparse Coefficient arity} (nonzero : p ≠ Sparse.zero) :
    p.terms ≠ [] := by
  intro empty
  apply nonzero
  cases p with
  | mk terms canonical =>
      cases empty
      rfl

/-- Constructively select a Gaussian-rational point strictly inside a product of proper boxes
where a nonzero canonical sparse polynomial evaluates nonzero. -/
def avoidBoxes : {arity : Nat} → (p : Sparse Coefficient arity) → p.terms ≠ [] →
    (boxes : Fin arity → Box) → (∀ i, (boxes i).Proper) →
    { pt : Fin arity → Coefficient // (∀ i, (boxes i).StrictContains (pt i)) ∧ p.eval pt ≠ 0 }
  | 0, p, nonempty, _, _ => by
      cases p with
      | mk terms canonical =>
          cases terms with
          | nil => exact False.elim (nonempty rfl)
          | cons first remaining =>
              cases remaining with
              | nil =>
                  cases first with
                  | mk monomial coeff =>
                      cases monomial with
                      | nil =>
                          refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
                          change coeff * 1 + 0 ≠ 0
                          rw [mul_one, add_zero]
                          exact canonical.1
              | cons second _ =>
                  cases first with
                  | mk m1 _ =>
                      cases second with
                      | mk m2 _ =>
                          cases m1
                          cases m2
                          exact False.elim canonical.2.1.1
  | arity + 1, p, nonempty, boxes, proper => by
      let d := maxHeadExp p.terms
      let lead := headCoeff p d
      have leadNonempty : lead.terms ≠ [] :=
        sliceTerms_ne_nil d p.terms (exists_mem_maxHeadExp p.terms nonempty)
      let tailResult := avoidBoxes lead leadNonempty (fun i => boxes i.succ) (fun i => proper i.succ)
      let q := specializeTail p tailResult.val
      have qNonzero : q.isZero = false := (specializeTail_degreeCount p tailResult.val tailResult.property.2).1
      let headResult := avoidBoxUnivariate q qNonzero (boxes 0) (proper 0)
      refine ⟨consEnv headResult.val tailResult.val, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact headResult.property.1
        · intro j; exact tailResult.property.1 j
      · rw [← eval_specializeTail]
        exact headResult.property.2

end Purelib.Polynomial.Multivariate.Gaussian.Avoidance
