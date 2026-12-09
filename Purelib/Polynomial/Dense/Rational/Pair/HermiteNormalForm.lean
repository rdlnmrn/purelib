module

public import Purelib.Polynomial.Dense.Rational.Bezout.Basic
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.GCD
import Purelib.Polynomial.Dense.Rational.Bezout.Factor
import Purelib.Polynomial.Dense.Rational.Bezout.GCD
import Purelib.Polynomial.Dense.Rational.Derivative.Degree
import Purelib.Polynomial.Dense.Rational.Divisibility
import Purelib.Polynomial.Dense.Rational.Pair.Reduction
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Power
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! Degree-decreasing Hermite reduction of arbitrary rational denominator tables. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Pair

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Bezout.Basic (CoprimeCertificate)
open Dense.Basic.DensePolynomial
open Dense.Derivative (derivative eval_derivative_mul)
open Purelib.Polynomial.Dense.GCD (extendedGCD gcd rightFactor)
open Reduction (reducedDenominator_isZero_false)
open Divisibility (EvalDvd evalEq_cancel_mul_left evalDvd_cancel_coprime_left evalDerivative_congr
  natDegree_eq_add_of_eval_mul natDegree_le_of_evalDvd)
open Dense.Power (power eval_power isZero_power_eq_false natDegree_power)

set_option genInjectivity false in
/-- One reduction of an arbitrary polynomial denominator with a nonconstant derivative gcd. -/
structure HermitePeel (numerator denominator : CoordinatePolynomial) where
  /-- Numerator of the extracted rational primitive. -/
  primitiveNumerator : CoordinatePolynomial
  /-- The reduced pole orders of the extracted primitive. -/
  primitiveDenominator : CoordinatePolynomial
  /-- The original repeated-factor gcd is nonzero. -/
  primitiveDefined : primitiveDenominator.isZero = false
  /-- Remaining numerator after the extracted derivative is subtracted. -/
  residualNumerator : CoordinatePolynomial
  /-- Original denominator with one copy of each repeated factor removed. -/
  residualDenominator : CoordinatePolynomial
  /-- The remaining denominator is nonzero. -/
  residualDefined : residualDenominator.isZero = false
  /-- The actual remaining denominator has smaller natural degree. -/
  degreeDrops : residualDenominator.natDegree < denominator.natDegree
  /-- The original denominator is divisible by the primitive and remainder denominators. -/
  denominatorFactors : ∀ x : Rational, denominator.eval x ≠ 0 →
    primitiveDenominator.eval x ≠ 0 ∧ residualDenominator.eval x ≠ 0
  /-- The polynomial identity obtained by clearing the derivative and remainder denominators. -/
  identity : ∀ x : Rational,
    numerator.eval x * (primitiveDenominator.eval x * primitiveDenominator.eval x) *
        residualDenominator.eval x =
      denominator.eval x *
        (((derivative primitiveNumerator).eval x * primitiveDenominator.eval x -
            primitiveNumerator.eval x * (derivative primitiveDenominator).eval x) *
          residualDenominator.eval x +
          residualNumerator.eval x * (primitiveDenominator.eval x * primitiveDenominator.eval x))

/-- Dividing a nonzero rational polynomial by its derivative gcd yields a squarefree factor. -/
private def radicalCoprime (q : CoordinatePolynomial) (nonzero : q.isZero = false) :
    CoprimeCertificate (rightFactor (derivative q) q) (derivative (rightFactor (derivative q) q)) := by
  let first := extendedGCD (derivative q) q
  let g := first.gcd
  let p₁ := first.pFactor
  let e := first.qFactor
  let second := extendedGCD (derivative e) e
  let d := second.gcd
  let f₁ := second.pFactor
  let f := second.qFactor
  have eNonzero : e.isZero = false := reducedDenominator_isZero_false (numerator := derivative q) nonzero
  have dNonzero : d.isZero = false := second.nonzero (.inr eNonzero)
  have dConstant : d.natDegree = 0 := by
    by_cases zero : d.natDegree = 0
    · exact zero
    · exfalso
      have dPositive : 0 < d.natDegree := Nat.pos_of_ne_zero zero
      have gNonzero : g.isZero = false := first.nonzero (.inr nonzero)
      have eDiv : EvalDvd d e := ⟨f, fun x => (second.qIdentity x).trans (eval_mul _ _ _).symm⟩
      have epCoprime := Reduction.reducedPairCoprime (derivative q) q
      have dpCoprime := Divisibility.evalCoprime_of_evalDvd_left eDiv
        ⟨epCoprime.left, epCoprime.right, epCoprime.identity⟩
      have diffD (x : Rational) :
          (derivative d).eval x * f.eval x = d.eval x * (f₁.eval x - (derivative f).eval x) := by
        have de := evalDerivative_congr (last := d * f)
          (fun y => (second.qIdentity y).trans (eval_mul _ _ _).symm) x
        rw [eval_derivative_mul, second.pIdentity] at de
        calc
          _ = ((derivative d).eval x * f.eval x + d.eval x * (derivative f).eval x) -
              d.eval x * (derivative f).eval x := by ring1
          _ = _ := by rw [← de]; ring1
      have powers : ∀ k : Nat, EvalDvd (power d k) g := by
        intro k
        induction k with
        | zero => exact ⟨g, fun x => by rw [eval_mul, eval_power, pow_zero, one_mul]⟩
        | succ k ih =>
          obtain ⟨h, hRead⟩ := ih
          have hMul : EvalDvd d (p₁ * h) := by
            refine ⟨scale (k : Rational) (h * (f₁ - derivative f)) + derivative h * f + h * f₁, ?_⟩
            refine evalEq_cancel_mul_left (isZero_power_eq_false dNonzero k) fun x => ?_
            have dq := evalDerivative_congr (last := g * e)
              (fun y => (first.qIdentity y).trans (eval_mul _ _ _).symm) x
            rw [eval_derivative_mul, first.pIdentity] at dq
            have dg := evalDerivative_congr hRead x
            rw [eval_derivative_mul] at dg
            have gEval : g.eval x = (power d k).eval x * h.eval x := (hRead x).trans (eval_mul _ _ _)
            have powDeriv : (derivative (power d k)).eval x * d.eval x =
                (k : Rational) * (power d k).eval x * (derivative d).eval x := by
              rw [Dense.Power.eval_derivative_power_mul, eval_power]
            simp only [eval_mul, eval_add, eval_sub, eval_scale]
            calc
              (power d k).eval x * (p₁.eval x * h.eval x) = g.eval x * p₁.eval x := by rw [gEval]; ring1
              _ = (derivative g).eval x * e.eval x + g.eval x * (derivative e).eval x := dq
              _ = ((derivative (power d k)).eval x * d.eval x) * (h.eval x * f.eval x) +
                  (power d k).eval x * (d.eval x * ((derivative h).eval x * f.eval x + h.eval x * f₁.eval x)) := by
                rw [dg, gEval, second.qIdentity, second.pIdentity]; ring1
              _ = (power d k).eval x * (k : Rational) * h.eval x * ((derivative d).eval x * f.eval x) +
                  (power d k).eval x * (d.eval x * ((derivative h).eval x * f.eval x + h.eval x * f₁.eval x)) := by
                rw [powDeriv]; ring1
              _ = _ := by rw [diffD x]; ring1
          obtain ⟨rest, restRead⟩ := evalDvd_cancel_coprime_left dpCoprime hMul
          refine ⟨rest, fun x => ?_⟩
          change g.eval x = ((power d k * d) * rest).eval x
          rw [hRead x, eval_mul, restRead x, eval_mul, eval_mul, eval_mul]
          ring1
      have impossible := natDegree_le_of_evalDvd gNonzero (powers (g.natDegree + 1))
      rw [natDegree_power dNonzero] at impossible
      exact (Nat.not_succ_le_self g.natDegree) ((Nat.le_mul_of_pos_right _ dPositive).trans impossible)
  exact (Bezout.certificateOfConstantGCD (derivative e) e dNonzero dConstant).swap

/-- Remove one copy of every repeated factor at once using two derivative gcds and exact division.

If the original denominator is `q = g e` with `g = gcd(q,q')`, the
second gcd gives `g = u v` and `g' = u w`. The identity
`w e = v (q'/g - e')` shows that `v` divides `e`. The original
squarefree certificate for `e` makes the quotient `s = e/v` coprime
to `v`, and the second gcd supplies a modular inverse of `w`.
-/
def HermitePeel.reduce (numerator denominator : CoordinatePolynomial) (nonzero : denominator.isZero = false)
    (repeated : 0 < (gcd (derivative denominator) denominator).natDegree) :
    HermitePeel numerator denominator := by
  let first := extendedGCD (derivative denominator) denominator
  let g := first.gcd
  let e := first.qFactor
  let second := extendedGCD (derivative g) g
  let u := second.gcd
  let v := second.qFactor
  let w := second.pFactor
  have gNonzero : g.isZero = false := first.nonzero (.inr nonzero)
  have eNonzero : e.isZero = false :=
    reducedDenominator_isZero_false (numerator := derivative denominator) nonzero
  have uNonzero : u.isZero = false := second.nonzero (.inr gNonzero)
  have vNonzero : v.isZero = false := reducedDenominator_isZero_false (numerator := derivative g) gNonzero
  have vPositive : 0 < v.natDegree := by
    have gDerivativeNonzero := Derivative.Degree.derivative_isZero_false gNonzero repeated
    have uSmaller := (second.degreeLeLeft gDerivativeNonzero).trans_lt
      (Dense.Derivative.derivative_natDegree_lt gNonzero repeated)
    have degree := natDegree_eq_add_of_eval_mul uNonzero vNonzero second.qIdentity
    rw [degree] at uSmaller
    exact Nat.pos_of_ne_zero (fun zero => (Nat.lt_irrefl _ (by rwa [zero, Nat.add_zero] at uSmaller)))
  let modular : CoprimeCertificate v w := Reduction.reducedPairCoprime (derivative g) g
  have vDividesE : EvalDvd v e := by
    have divides : EvalDvd v (w * e) := by
      refine ⟨first.pFactor - derivative e, evalEq_cancel_mul_left uNonzero fun x => ?_⟩
      have differentiated := evalDerivative_congr (last := g * e)
        (fun x => (first.qIdentity x).trans (eval_mul _ _ _).symm) x
      rw [eval_derivative_mul, first.pIdentity, second.pIdentity, second.qIdentity] at differentiated
      simp only [eval_mul, eval_sub]
      calc
        _ = (u.eval x * w.eval x) * e.eval x := by ring1
        _ = g.eval x * (first.pFactor.eval x - (derivative e).eval x) := by
          rw [second.qIdentity]
          calc
            _ = (u.eval x * v.eval x * first.pFactor.eval x) -
                (u.eval x * v.eval x * (derivative e).eval x) := by
                  rw [differentiated]
                  ring1
            _ = _ := by ring1
        _ = _ := by rw [second.qIdentity]; ring1
    exact evalDvd_cancel_coprime_left ⟨modular.left, modular.right, modular.identity⟩ divides
  let s := (divMod e v).quotient
  have divided := Divisibility.divMod_remainder_isZero_of_evalDvd e v vNonzero vDividesE
  have split (x : Rational) : e.eval x = v.eval x * s.eval x := by
    have equation := divMod_eval_equation e v x
    change (divMod e v).remainder.eval x + v.eval x * s.eval x = _ at equation
    rw [eval_eq_zero_of_isZero divided, zero_add] at equation
    exact equation.symm
  have eFactors := Factorization.factorizationOfEvals e v s split
  have sNonzero := Factorization.right_isZero_false eNonzero first.qFactorNormalized eFactors
  let vs := Bezout.factorsCoprime (radicalCoprime denominator nonzero) vNonzero eFactors
  let inverse := Bezout.coprimeWithProduct modular vs
    (Factorization.factorizationOfEvals (w * s) w s (fun x => eval_mul w s x))
  let a := -(numerator * inverse.right)
  let b := numerator * inverse.left - derivative a * s
  let residualDen := g * s
  have eDegree := natDegree_eq_add_of_eval_mul vNonzero sNonzero split
  have originalDegree := natDegree_eq_add_of_eval_mul gNonzero eNonzero first.qIdentity
  have residualDegree : residualDen.natDegree < denominator.natDegree := by
    rw [natDegree_mul gNonzero sNonzero, originalDegree, eDegree, Nat.add_comm v.natDegree]
    exact Nat.add_lt_add_left (Nat.lt_add_of_pos_right vPositive) _
  refine ⟨a, g, gNonzero, b, residualDen, isZero_mul_eq_false gNonzero sNonzero, residualDegree, ?_, ?_⟩
  · intro x available
    have gClear : g.eval x ≠ 0 := fun zero => available (by rw [first.qIdentity, zero, zero_mul])
    have sClear : s.eval x ≠ 0 := fun zero => available (by rw [first.qIdentity, split, zero, mul_zero, mul_zero])
    exact ⟨gClear, fun zero => by
      rw [eval_mul] at zero
      exact sClear (Purelib.Data.Rat.Fraction.mul_left_cancel_of_nonzero gClear
        (zero.trans (mul_zero _).symm))⟩
  · intro x
    have paid := inverse.identity x
    rw [eval_mul] at paid
    have aRead : a.eval x = -(numerator.eval x * inverse.right.eval x) := by
      rw [show a = -(numerator * inverse.right) from rfl, eval_neg, eval_mul]
    have bRead : b.eval x = numerator.eval x * inverse.left.eval x - (derivative a).eval x * s.eval x := by
      rw [show b = numerator * inverse.left - derivative a * s from rfl, eval_sub, eval_mul, eval_mul]
    have read : numerator.eval x =
        s.eval x * ((derivative a).eval x * v.eval x - a.eval x * w.eval x) + b.eval x * v.eval x := by
      rw [aRead, bRead]
      calc
        _ = numerator.eval x *
            (inverse.left.eval x * v.eval x + inverse.right.eval x * (w.eval x * s.eval x)) := by
              rw [← paid, mul_one]
        _ = _ := by ring1
    rw [first.qIdentity, split, eval_mul, second.pIdentity, second.qIdentity, read]
    ring1

set_option genInjectivity false in
/-- The complete degree-decreasing Hermite reduction of a rational polynomial pair. -/
inductive HermiteNormalForm : CoordinatePolynomial → CoordinatePolynomial → Type where
  /-- The remaining denominator is squarefree and needs no further Hermite step. -/
  | squarefree {numerator denominator : CoordinatePolynomial}
      (certificate : CoprimeCertificate denominator (derivative denominator)) :
      HermiteNormalForm numerator denominator
  /-- Retain the extracted derivative and continue on its smaller denominator. -/
  | lower {numerator denominator : CoordinatePolynomial} (step : HermitePeel numerator denominator)
      (tail : HermiteNormalForm step.residualNumerator step.residualDenominator) :
      HermiteNormalForm numerator denominator

namespace HermiteNormalForm

/-- Compute the full finite reduction, retaining each derivative and the terminal denominator. -/
def reduce (numerator denominator : CoordinatePolynomial) (nonzero : denominator.isZero = false) :
    HermiteNormalForm numerator denominator := by
  let common := gcd (derivative denominator) denominator
  if constant : common.natDegree = 0 then
    exact .squarefree (Bezout.certificateOfConstantGCD (derivative denominator) denominator
      (Dense.GCD.gcd_isZero_false (.inr nonzero)) constant).swap
  else
    let step := HermitePeel.reduce numerator denominator nonzero (Nat.pos_of_ne_zero constant)
    exact .lower step (reduce step.residualNumerator step.residualDenominator step.residualDefined)
termination_by denominator.natDegree
decreasing_by exact step.degreeDrops

end HermiteNormalForm

end Purelib.Polynomial.Dense.Rational.Pair

end
