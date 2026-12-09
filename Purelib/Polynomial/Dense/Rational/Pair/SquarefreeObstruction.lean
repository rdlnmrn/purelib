module

public import Purelib.Polynomial.Dense.Rational.Divisibility
public import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Dense.GCD
import Purelib.Polynomial.Dense.Power
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-! A squarefree denominator obstruction to formal rational primitives. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Pair

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Divisibility (EvalCoprime EvalDvd evalEq_cancel_mul_left evalDvd_cancel_coprime_left evalDerivative_congr)
open Dense.Basic.DensePolynomial
open Dense.Derivative (derivative eval_derivative_mul)
open Dense.Power (power eval_power isZero_power_eq_false natDegree_power)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)
open GCD (gcd leftFactor rightFactor leftFactor_eval_identity rightFactor_eval_identity)

private theorem squarefree_divides_of_divides_square {q b : CoordinatePolynomial}
    (nonzero : q.isZero = false)
    (squarefree : EvalCoprime q (derivative q)) (divides : EvalDvd q (b * b)) : EvalDvd q b := by
  let g := gcd q b
  let u := leftFactor q b
  let v := rightFactor q b
  have gNonzero : g.isZero = false := GCD.gcd_isZero_false (Or.inl nonzero)
  have qRead (x : Rational) : q.eval x = g.eval x * u.eval x := leftFactor_eval_identity q b x
  have bRead (x : Rational) : b.eval x = g.eval x * v.eval x := rightFactor_eval_identity q b x
  have gu : EvalCoprime g u :=
    Divisibility.evalCoprime_factors_of_squarefree (fun x => by rw [eval_mul, qRead]) squarefree
  have uv : EvalCoprime u v :=
    ⟨GCD.factorLeftCoefficient q b, GCD.factorRightCoefficient q b, GCD.reducedFactors_eval_identity q b⟩
  have vu := Divisibility.evalCoprime_symm uv
  have vv := Divisibility.evalCoprime_symm (Divisibility.evalCoprime_mul_left vu vu)
  have product : EvalDvd u ((v * v) * g) := by
    obtain ⟨tail, identity⟩ := divides
    refine ⟨tail, evalEq_cancel_mul_left gNonzero fun x => ?_⟩
    have read := identity x
    rw [eval_mul, eval_mul, qRead, bRead] at read
    rw [eval_mul, eval_mul, eval_mul]
    calc
      _ = (g.eval x * v.eval x) * (g.eval x * v.eval x) := by ring1
      _ = _ := by rw [read]; ring1
  have uDividesG := evalDvd_cancel_coprime_left vv product
  have uDividesOne : EvalDvd u (constant 1) :=
    evalDvd_cancel_coprime_left (Divisibility.evalCoprime_symm gu) (by
      obtain ⟨tail, identity⟩ := uDividesG
      exact ⟨tail, fun x => by rw [eval_mul, eval_constant, mul_one]; exact identity x⟩)
  obtain ⟨unit, unitRead⟩ := uDividesOne
  refine ⟨v * unit, fun x => ?_⟩
  rw [eval_mul, eval_mul, qRead, bRead]
  have invertible := unitRead x
  rw [eval_constant, eval_mul] at invertible
  calc
    _ = (g.eval x * v.eval x) * (u.eval x * unit.eval x) := by rw [← invertible, mul_one]
    _ = _ := by ring1

/-- A nonconstant squarefree denominator in a reduced integrand obstructs every reduced rational primitive.

The cleared derivative identity first forces the denominator to divide the
candidate denominator. Its derivative then forces each successive power
to divide that same nonzero candidate denominator, contradicting its degree.
-/
theorem no_reduced_primitive_of_squarefree {p q a b : CoordinatePolynomial}
    (positive : 0 < q.natDegree)
    (bNonzero : b.isZero = false) (squarefree : EvalCoprime q (derivative q))
    (integrandReduced : EvalCoprime q p) (primitiveReduced : EvalCoprime b a)
    (candidate : ∀ x, q.eval x *
        ((derivative a).eval x * b.eval x - a.eval x * (derivative b).eval x) =
          p.eval x * (b.eval x * b.eval x)) : False := by
  have qNonzero : q.isZero = false := by
    cases zero : q.isZero with
    | false => rfl
    | true =>
      have zeroDeg : q.natDegree = 0 := by
        change q.normalize.coeffs.length - 1 = 0
        have empty : q.normalize.coeffs = [] := by
          unfold isZero at zero
          cases cs : q.normalize.coeffs with
          | nil => rfl
          | cons _ _ => rw [cs] at zero; cases zero
        rw [empty]; rfl
      rw [zeroDeg] at positive
      exact (Nat.lt_irrefl 0 positive).elim
  have squareDivides : EvalDvd q (b * b) := evalDvd_cancel_coprime_left integrandReduced
    ⟨derivative a * b - a * derivative b, fun x => by
      simp only [eval_mul, eval_sub]
      exact (candidate x).symm⟩
  have divides := squarefree_divides_of_divides_square qNonzero squarefree squareDivides
  have qa := Divisibility.evalCoprime_of_evalDvd_left divides primitiveReduced
  have powers : ∀ order : Nat, EvalDvd (power q (order + 1)) b := by
    intro order
    induction order with
    | zero =>
      refine Divisibility.evalDvd_of_evalEq_divisor ?_ divides
      intro x
      rw [eval_power, pow_one]
    | succ order prev =>
      let k := order + 1
      let f := power q k
      obtain ⟨tail, reads⟩ := prev
      have diff := evalDerivative_congr reads
      have read (x : Rational) : b.eval x = f.eval x * tail.eval x :=
        (reads x).trans (eval_mul _ _ _)
      have step (x : Rational) :
          q.eval x * ((derivative a).eval x * tail.eval x - a.eval x * (derivative tail).eval x) -
            (k : Rational) * a.eval x * (derivative q).eval x * tail.eval x =
              p.eval x * (f.eval x * (tail.eval x * tail.eval x)) := by
        let left := q * (derivative a * tail - a * derivative tail) -
          scale (k : Rational) (a * derivative q * tail)
        let right := p * (f * (tail * tail))
        have cancel := evalEq_cancel_mul_left (isZero_power_eq_false qNonzero k)
          (left := left) (right := right) fun y => by
          have readDerivative := diff y
          rw [eval_derivative_mul] at readDerivative
          have powerDerivative :
              (derivative f).eval y * q.eval y = (k : Rational) * f.eval y * (derivative q).eval y := by
            change (derivative (power q k)).eval y * q.eval y = _
            rw [Dense.Power.eval_derivative_power_mul, eval_power]
          have original := candidate y
          rw [read y, readDerivative] at original
          dsimp only [left, right]
          simp only [eval_mul, eval_sub, eval_scale]
          calc
            _ = q.eval y * ((derivative a).eval y * (f.eval y * tail.eval y) -
                a.eval y * ((derivative f).eval y * tail.eval y + f.eval y * (derivative tail).eval y)) := by
                  rw [show q.eval y * ((derivative a).eval y * (f.eval y * tail.eval y) -
                    a.eval y * ((derivative f).eval y * tail.eval y + f.eval y * (derivative tail).eval y)) =
                    f.eval y * (q.eval y * ((derivative a).eval y * tail.eval y -
                      a.eval y * (derivative tail).eval y)) -
                    a.eval y * tail.eval y * ((derivative f).eval y * q.eval y) by ring1,
                    powerDerivative]
                  ring1
            _ = _ := original.trans (by ring1)
        have paid := cancel x
        dsimp only [left, right] at paid
        simpa only [eval_mul, eval_sub, eval_scale, mul_assoc] using paid
      have kNonzero : (k : Rational) ≠ 0 := (ne_of_gt (natCast_pos_direct (Nat.zero_lt_succ order)))
      have qDividesF : EvalDvd q f := ⟨power q order, fun x => by
        change (power q (order + 1)).eval x = _
        rw [eval_power, eval_mul, eval_power, pow_succ, mul_comm]⟩
      have qDividesTail : EvalDvd q tail := by
        obtain ⟨rest, fRead⟩ := qDividesF
        have product : EvalDvd q ((a * derivative q) * tail) := by
          refine ⟨scale ((k : Rational)⁻¹)
            (derivative a * tail - a * derivative tail - p * (rest * (tail * tail))), fun x => ?_⟩
          have equality := step x
          rw [fRead x, eval_mul] at equality
          have rearrange :
              (k : Rational) * (a.eval x * (derivative q).eval x * tail.eval x) =
                q.eval x * ((derivative a).eval x * tail.eval x - a.eval x * (derivative tail).eval x -
                  p.eval x * (rest.eval x * (tail.eval x * tail.eval x))) := by
            calc
              _ = q.eval x * ((derivative a).eval x * tail.eval x - a.eval x * (derivative tail).eval x) -
                  (q.eval x * ((derivative a).eval x * tail.eval x - a.eval x * (derivative tail).eval x) -
                    (k : Rational) * a.eval x * (derivative q).eval x * tail.eval x) := by ring1
              _ = _ := by rw [equality]; ring1
          simp only [eval_mul, eval_sub, eval_scale]
          have inv := Purelib.Data.Rat.Fraction.Field.inv_mul_cancel (k : Rational) kNonzero
          calc
            _ = (k : Rational)⁻¹ * ((k : Rational) * (a.eval x * (derivative q).eval x * tail.eval x)) := by
              rw [← mul_assoc, inv, one_mul]
            _ = _ := by rw [rearrange]; ring1
        have pair := Divisibility.evalCoprime_mul_left
          (Divisibility.evalCoprime_symm qa) (Divisibility.evalCoprime_symm squarefree)
        exact evalDvd_cancel_coprime_left (Divisibility.evalCoprime_symm pair) product
      obtain ⟨rest, tailRead⟩ := qDividesTail
      refine ⟨rest, fun x => ?_⟩
      rw [read x, tailRead x, eval_mul, eval_mul, eval_power, pow_succ]
      change q.eval x ^ k * (q.eval x * rest.eval x) = _
      rw [eval_power]
      ring1
  have impossible := Divisibility.natDegree_le_of_evalDvd bNonzero (powers b.natDegree)
  rw [natDegree_power qNonzero] at impossible
  exact (Nat.not_succ_le_self b.natDegree) ((Nat.le_mul_of_pos_right _ positive).trans impossible)

end Purelib.Polynomial.Dense.Rational.Pair

end
