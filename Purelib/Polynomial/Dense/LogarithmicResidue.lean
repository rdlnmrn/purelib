module

public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Power
import Purelib.Algebra.Galois.NormalBasis
import Purelib.Polynomial.Dense.Division.Synthetic
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Data.Nat.Subtraction
import Purelib.Tactic.Ring

/-! Finite multiplicities and residues of polynomial logarithmic derivatives. -/

namespace Purelib.Polynomial.Dense

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Galois (CharZeroField charZero_isZero_of_eval_zero one_ne_zero_of_charZero)
open Basic.DensePolynomial
open Basic (DensePolynomial)
open Derivative

/-- Cancel a nonzero polynomial from an identity of products. -/
private theorem difference_zero_of_product_eval_eq {K : Type*} [ExplicitField K] [DecidableEq K]
    (charZero : CharZeroField K) (factor left right : DensePolynomial K) (nonzero : factor.isZero = false)
    (equal : ∀ x, factor.eval x * left.eval x = factor.eval x * right.eval x) :
    (left - right).isZero = true := by
  cases zero : (left - right).isZero with
  | true => rfl
  | false =>
    have impossible : (factor * (left - right)).isZero = true := by
      apply charZero_isZero_of_eval_zero charZero
      intro x
      rw [eval_mul, eval_sub]
      calc
        _ = factor.eval x * left.eval x - factor.eval x * right.eval x := by ring1
        _ = 0 := by rw [equal]; ring1
    rw [isZero_mul_eq_false nonzero zero] at impossible
    exact Bool.noConfusion impossible

/-- A nonzero polynomial of degree zero never vanishes. -/
private theorem eval_ne_zero_of_natDegree_eq_zero {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} (nonzero : p.isZero = false) (degreeZero : p.natDegree = 0) (point : K) :
    p.eval point ≠ 0 := by
  have constant := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nonzero degreeZero
  rw [← DensePolynomial.eval_normalize, constant, DensePolynomial.eval_constant]
  exact DensePolynomial.leadingCoeff_ne_zero nonzero

/-- Evaluation of the monic linear polynomial vanishing at the given point. -/
private theorem eval_linear {K : Type*} [ExplicitField K] [DecidableEq K] (point x : K) :
    (⟨[1, -point]⟩ : DensePolynomial K).eval x = x - point := by
  change (0 * x + 1) * x + -point = x - point
  ring1

/-- Every power of a monic linear factor is nonzero, as witnessed one unit from its root. -/
private theorem linear_power_nonzero {K : Type*} [ExplicitField K] [DecidableEq K] (charZero : CharZeroField K)
    (point : K) (order : Nat) : (Power.power (⟨[1, -point]⟩ : DensePolynomial K) order).isZero = false := by
  apply isZero_false_of_eval_ne (x := point + 1)
  rw [Power.eval_power, eval_linear, show point + 1 - point = 1 by ring1, one_pow]
  exact one_ne_zero_of_charZero charZero

public section

/-- An exact linear-factor exponent, witnessed by a polynomial cofactor regular at the point. -/
@[expose] def HasRootOrder {K : Type*} [ExplicitField K] [DecidableEq K] (p : DensePolynomial K)
    (point : K) (order : Nat) : Prop :=
  ∃ residual : DensePolynomial K, residual.eval point ≠ 0 ∧ ∀ x, p.eval x = (x - point) ^ order * residual.eval x

/-- Any exhibited linear power dividing the polynomial bounds its exact vanishing order from below. -/
theorem HasRootOrder.le_of_factorization {K : Type*} [ExplicitField K] [DecidableEq K] (charZero : CharZeroField K)
    {p : DensePolynomial K} {point : K} {m n : Nat} (first : HasRootOrder p point m)
    (b : DensePolynomial K) (hb : ∀ x, p.eval x = (x - point) ^ n * b.eval x) : n ≤ m := by
  apply Nat.le_of_not_gt
  intro less
  obtain ⟨a, regular, ha⟩ := first
  let linear : DensePolynomial K := ⟨[1, -point]⟩
  let common := Power.power linear m
  have nz := linear_power_nonzero charZero point m
  let rest := Power.power linear (n - m) * b
  have equal := difference_zero_of_product_eval_eq charZero common a rest nz (fun x => by
    rw [show common.eval x = _ from Power.eval_power linear m x, eval_linear,
      show rest.eval x = _ from eval_mul _ _ x, Power.eval_power, eval_linear, ← mul_assoc, ← pow_add,
      Purelib.Data.Nat.Subtraction.add_sub_of_le less.le, ← ha, ← hb])
  have diff := eval_eq_zero_of_isZero equal point
  have extra : n - m = (n - m - 1) + 1 := (Nat.sub_add_cancel (Purelib.Data.Nat.Subtraction.sub_pos_of_lt less)).symm
  rw [eval_sub, show rest.eval point = _ from eval_mul _ _ point, Power.eval_power, eval_linear, sub_self, extra,
    pow_succ, mul_zero, zero_mul] at diff
  exact regular ((show a.eval point - 0 = a.eval point by ring1).symm.trans diff)

/-- In characteristic zero, any two regular-cofactor factorizations at a point have the same exponent. -/
theorem HasRootOrder.unique {K : Type*} [ExplicitField K] [DecidableEq K] (charZero : CharZeroField K)
    {p : DensePolynomial K} {point : K} {m n : Nat} (first : HasRootOrder p point m)
    (second : HasRootOrder p point n) : m = n := by
  apply Nat.le_antisymm
  · obtain ⟨a, _, ha⟩ := first
    exact second.le_of_factorization charZero a ha
  · obtain ⟨b, _, hb⟩ := second
    exact first.le_of_factorization charZero b hb

/-- A nonvanishing polynomial value has exact root order zero. -/
theorem HasRootOrder.of_ne_zero {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} {point : K} (clear : p.eval point ≠ 0) : HasRootOrder p point 0 :=
  ⟨p, clear, fun x => by rw [pow_zero, one_mul]⟩

/-- A certified root order is positive precisely when the polynomial vanishes at the point. -/
theorem HasRootOrder.eval_eq_zero_iff {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} {point : K} {m : Nat} (order : HasRootOrder p point m) :
    0 < m ↔ p.eval point = 0 := by
  obtain ⟨residual, regular, factored⟩ := order
  have atPoint := factored point
  rw [sub_self] at atPoint
  cases m with
  | zero =>
    rw [pow_zero, one_mul] at atPoint
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun z => (regular (atPoint.symm.trans z)).elim⟩
  | succ k =>
    rw [pow_succ, mul_zero, zero_mul] at atPoint
    exact ⟨fun _ => atPoint, fun _ => Nat.zero_lt_succ _⟩

/-- A certified root order is zero precisely when the polynomial does not vanish at the point. -/
theorem HasRootOrder.order_zero_iff {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} {point : K} {m : Nat} (order : HasRootOrder p point m) :
    m = 0 ↔ p.eval point ≠ 0 := by
  constructor
  · intro zero root
    exact Nat.not_lt_of_ge zero.le (order.eval_eq_zero_iff.mpr root)
  · intro clear
    exact Nat.eq_zero_of_not_pos fun pos => clear (order.eval_eq_zero_iff.mp pos)

/-- Nonzero scalar multiplication preserves exact root order. -/
theorem HasRootOrder.scale {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} {point c : K} {m : Nat} (hc : c ≠ 0) (order : HasRootOrder p point m) :
    HasRootOrder (DensePolynomial.scale c p) point m := by
  obtain ⟨residual, regular, factored⟩ := order
  refine ⟨DensePolynomial.scale c residual, ?_, fun x => ?_⟩
  · rw [eval_scale]
    exact ExplicitField.mul_ne_zero hc regular
  · rw [eval_scale, eval_scale, factored x]
    generalize (x - point) ^ m = pm
    ring1

/-- A root with nonvanishing formal derivative has exact order one. -/
theorem HasRootOrder.of_simple {K : Type*} [ExplicitField K] [DecidableEq K] (charZero : CharZeroField K)
    {p : DensePolynomial K} {point : K} (root : p.eval point = 0)
    (simple : (derivative p).eval point ≠ 0) : HasRootOrder p point 1 := by
  let division := Division.Synthetic.divide p point
  let linear : DensePolynomial K := ⟨[1, -point]⟩
  have factored (x : K) : p.eval x = (x - point) * division.quotient.eval x := by
    rw [division.eval_eq, division.remainder_eval, root, add_zero]
  have diff : (p - linear * division.quotient).isZero = true := by
    apply charZero_isZero_of_eval_zero charZero
    intro x
    rw [eval_sub, eval_mul, factored, show linear.eval x = x - point from eval_linear point x]
    ring1
  have slope := eval_derivative_eq_of_sub_isZero diff point
  rw [eval_derivative_mul, show linear.eval point = point - point from eval_linear point point] at slope
  refine ⟨division.quotient, fun zero => simple ?_, fun x => (factored x).trans (by rw [pow_one])⟩
  rw [slope, zero]
  ring1

/-- Negation preserves exact root order. -/
theorem HasRootOrder.neg {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} {point : K} {m : Nat} (order : HasRootOrder p point m) :
    HasRootOrder (-p) point m := by
  obtain ⟨residual, regular, factored⟩ := order
  refine ⟨-residual, ?_, fun x => ?_⟩
  · rw [eval_neg]
    intro z
    exact regular (by
      have h := congrArg Neg.neg z
      rw [_root_.neg_neg, neg_zero] at h
      exact h)
  · rw [eval_neg, eval_neg, factored x]
    generalize (x - point) ^ m = pm
    ring1

/-- Exact root orders add under polynomial multiplication over any explicit field. -/
theorem HasRootOrder.mul {K : Type*} [ExplicitField K] [DecidableEq K]
    {p q : DensePolynomial K} {point : K} {m n : Nat}
    (first : HasRootOrder p point m) (second : HasRootOrder q point n) :
    HasRootOrder (p * q) point (m + n) := by
  obtain ⟨a, ha, fa⟩ := first
  obtain ⟨b, hb, fb⟩ := second
  refine ⟨a * b, ?_, fun x => ?_⟩
  · rw [eval_mul]
    exact ExplicitField.mul_ne_zero ha hb
  · rw [eval_mul, eval_mul, fa x, fb x, pow_add]
    generalize (x - point) ^ m = pm
    generalize (x - point) ^ n = pn
    ring1

private theorem mul_pow_comm {K : Type*} [CommRing K] (a b : K) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => by rw [pow_zero, pow_zero, pow_zero, one_mul]
  | k + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow_comm a b k]
    generalize a ^ k = ak
    generalize b ^ k = bk
    ring1

/-- Raising to a natural power multiplies exact root order by the exponent. -/
theorem HasRootOrder.pow {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} {point : K} {m : Nat}
    (order : HasRootOrder p point m) (k : Nat) :
    HasRootOrder (Power.power p k) point (m * k) := by
  obtain ⟨residual, regular, factored⟩ := order
  refine ⟨Power.power residual k, ?_, fun x => ?_⟩
  · rw [Power.eval_power]
    exact ExplicitField.pow_ne_zero_of_ne_zero regular k
  · rw [Power.eval_power, Power.eval_power, factored x, mul_pow_comm, pow_mul]

/-- Successive synthetic division removes every occurrence of a displayed
linear factor. Each division lowers the finite degree by one. -/
theorem factor_at_point {K : Type*} [ExplicitField K] [DecidableEq K] (p : DensePolynomial K) (point : K)
    (nonzero : p.isZero = false) :
    ∃ order ≤ p.natDegree, HasRootOrder p point order := by
  suffices bounded : ∀ fuel (polynomial : DensePolynomial K), polynomial.natDegree ≤ fuel →
      polynomial.isZero = false →
      ∃ order ≤ fuel, HasRootOrder polynomial point order from
    bounded p.natDegree p (Nat.le_refl _) nonzero
  intro fuel
  induction fuel with
  | zero =>
    intro polynomial degree nonzero
    exact ⟨0, Nat.zero_le _, polynomial,
      eval_ne_zero_of_natDegree_eq_zero nonzero (Nat.eq_zero_of_le_zero degree) point,
      fun x => by rw [pow_zero, one_mul]⟩
  | succ fuel ih =>
    intro polynomial degree nonzero
    by_cases zero : polynomial.eval point = 0
    · let original := polynomial.normalize
      have normalized : original.normalize = original := DensePolynomial.normalize_normalize _
      have originalNonzero : original.isZero = false := (DensePolynomial.isZero_normalize _).trans nonzero
      have positive : 0 < original.natDegree := by
        apply Nat.pos_of_ne_zero
        intro degreeZero
        exact eval_ne_zero_of_natDegree_eq_zero originalNonzero degreeZero point
          ((DensePolynomial.eval_normalize _ _).trans zero)
      let division := Dense.Division.Synthetic.divide original point
      have leading := DensePolynomial.leadingCoeff_ne_zero originalNonzero
      have quotientNonzero : division.quotient.isZero = false := by
        cases quotientZero : division.quotient.isZero with
        | false => rfl
        | true =>
          have head := division.quotient_leadingCoeff normalized positive leading
          have collapsed := DensePolynomial.normalize_eq_zero_of_isZero quotientZero
          change division.quotient.normalize.coeffs.headD 0 = original.leadingCoeff at head
          rw [collapsed] at head
          exact (leading head.symm).elim
      have quotientDegree := division.quotient_degree normalized positive leading
      have bound : division.quotient.natDegree ≤ fuel := by
        apply Nat.le_of_succ_le_succ
        change division.quotient.natDegree + 1 ≤ fuel + 1
        rw [quotientDegree, show original.natDegree = polynomial.natDegree from DensePolynomial.natDegree_normalize _]
        exact degree
      obtain ⟨order, le, residual, clear, factored⟩ := ih division.quotient bound quotientNonzero
      have remainderZero := division.remainder_eval.trans ((DensePolynomial.eval_normalize _ _).trans zero)
      refine ⟨order + 1, Nat.succ_le_succ le, residual, clear, fun x => ?_⟩
      rw [← DensePolynomial.eval_normalize, division.eval_eq, remainderZero, factored x, pow_succ]
      generalize (x - point) ^ order = powerValue
      ring1
    · exact ⟨0, Nat.zero_le _, polynomial, zero, fun x => by rw [pow_zero, one_mul]⟩

/-- The scalar residue of a reduced weighted logarithmic derivative.

The cross identity represents `p' q / p` using the supplied pair. A root
of `p` is a pole exactly when the weight there is nonzero. Every surviving
pole is simple and its residue is the product of the multiplicity and weight.
-/
theorem weightedResidue {K : Type*} [ExplicitField K] [DecidableEq K]
    (charZero : CharZeroField K) {defining weight top bottom : DensePolynomial K}
    (definingNonzero : defining.isZero = false)
    (represents : ∀ x, defining.eval x * top.eval x =
      (derivative defining).eval x * weight.eval x * bottom.eval x)
    {point : K} (root : defining.eval point = 0)
    (topClear : bottom.eval point = 0 → top.eval point ≠ 0) :
    ∃ multiplicity : Nat, 0 < multiplicity ∧ multiplicity ≤ defining.natDegree ∧
      HasRootOrder defining point multiplicity ∧ (bottom.eval point = 0 ↔ weight.eval point ≠ 0) ∧
      (bottom.eval point = 0 → (derivative bottom).eval point ≠ 0 ∧
        top.eval point = (multiplicity : K) * weight.eval point * (derivative bottom).eval point) := by
  obtain ⟨order, bound, residual, residualClear, factored⟩ := factor_at_point defining point definingNonzero
  cases order with
  | zero =>
    have impossible := factored point
    rw [root, pow_zero, one_mul] at impossible
    exact (residualClear impossible.symm).elim
  | succ order =>
    let linear : DensePolynomial K := ⟨[1, -point]⟩
    have linearDerivative (x : K) : (derivative linear).eval x = 1 := by
      rw [eval_derivative]
      change ((0 * x + 0) * x + (0 * x + 1) : K) = 1
      ring1
    let power := Power.power linear order
    let polynomial := Power.power linear (order + 1) * residual
    let multiplicity : K := (order : K) + 1
    let regular := DensePolynomial.constant multiplicity * residual + linear * derivative residual
    have definingDiff : (defining - polynomial).isZero = true := by
      apply charZero_isZero_of_eval_zero charZero
      intro x
      rw [eval_sub, factored x, show polynomial = Power.power linear (order + 1) * residual from rfl,
        eval_mul, Power.eval_power, eval_linear]
      generalize (x - point) ^ (order + 1) = powerValue
      ring1
    have powerNonzero := linear_power_nonzero charZero point order
    have regularEval (x : K) : regular.eval x =
        multiplicity * residual.eval x + linear.eval x * (derivative residual).eval x := by
      rw [show regular = DensePolynomial.constant multiplicity * residual +
        linear * derivative residual from rfl, eval_add, eval_mul, eval_mul, eval_constant]
    have derivativeEval (x : K) : (derivative defining).eval x = power.eval x * regular.eval x := by
      rw [eval_derivative_eq_of_sub_isZero definingDiff x]
      rw [show polynomial = Power.power linear (order + 1) * residual from rfl,
        eval_derivative_mul, Power.eval_derivative_power_succ, linearDerivative,
        Power.eval_power, pow_succ, regularEval,
        show power.eval x = linear.eval x ^ order from Power.eval_power linear order x]
      generalize linear.eval x ^ order = powerValue
      ring1
    have definingEval (x : K) : defining.eval x = power.eval x * (linear.eval x * residual.eval x) := by
      rw [factored x, show power.eval x = linear.eval x ^ order from Power.eval_power linear order x,
        eval_linear, pow_succ]
      generalize (x - point) ^ order = powerValue
      ring1
    have cross : (regular * weight * bottom - linear * residual * top).isZero = true := by
      apply difference_zero_of_product_eval_eq charZero power _ _ powerNonzero
      intro x
      rw [eval_mul, eval_mul, eval_mul, eval_mul]
      calc
        _ = (derivative defining).eval x * weight.eval x * bottom.eval x := by rw [derivativeEval]; ring1
        _ = defining.eval x * top.eval x := (represents x).symm
        _ = _ := by rw [definingEval]; ring1
    have linearZero : linear.eval point = 0 := by rw [eval_linear]; ring1
    have regularAt : regular.eval point = multiplicity * residual.eval point := by rw [regularEval, linearZero]; ring1
    have multiplicityCast : multiplicity = ((order + 1 : Nat) : K) := (Nat.cast_succ order).symm
    have multiplicityNonzero : multiplicity ≠ 0 := multiplicityCast.symm ▸ charZero _ (Nat.zero_lt_succ _)
    have regularClear : regular.eval point ≠ 0 :=
      regularAt.symm ▸ ExplicitField.mul_ne_zero multiplicityNonzero residualClear
    have fromPole (bottomZero : bottom.eval point = 0) :
        top.eval point = multiplicity * weight.eval point * (derivative bottom).eval point := by
      have differentiated := eval_derivative_eq_of_sub_isZero cross point
      rw [eval_derivative_mul, eval_derivative_mul _ top, eval_derivative_mul linear residual,
        eval_mul, eval_mul, bottomZero, linearZero, linearDerivative, regularAt] at differentiated
      symm
      apply ExplicitField.eq_of_mul_eq_mul_right residualClear
      calc
        _ = (derivative (regular * weight)).eval point * 0 +
            multiplicity * residual.eval point * weight.eval point * (derivative bottom).eval point := by ring1
        _ = (1 * residual.eval point + 0 * (derivative residual).eval point) * top.eval point +
            0 * residual.eval point * (derivative top).eval point := differentiated
        _ = _ := by ring1
    refine ⟨order + 1, Nat.zero_lt_succ _, bound, ⟨residual, residualClear, factored⟩, ⟨?_, ?_⟩, ?_⟩
    · intro bottomZero weightZero
      apply topClear bottomZero
      rw [fromPole bottomZero, weightZero, mul_zero, zero_mul]
    · intro weightClear
      have equal := eval_eq_zero_of_isZero cross point
      rw [eval_sub, eval_mul, eval_mul, eval_mul, eval_mul, linearZero, zero_mul, zero_mul] at equal
      by_cases bottomZero : bottom.eval point = 0
      · exact bottomZero
      · have impossible : regular.eval point * weight.eval point * bottom.eval point = 0 := calc
          _ = regular.eval point * weight.eval point * bottom.eval point - 0 := by ring1
          _ = 0 := equal
        exact (ExplicitField.mul_ne_zero
          (ExplicitField.mul_ne_zero regularClear weightClear) bottomZero impossible).elim
    · intro bottomZero
      refine ⟨?_, ?_⟩
      · intro derivativeZero
        apply topClear bottomZero
        rw [fromPole bottomZero, derivativeZero, mul_zero]
      · rw [← multiplicityCast]
        exact fromPole bottomZero

end

end Purelib.Polynomial.Dense
