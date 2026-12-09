module

public import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Division.CancelLead
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Bool.Decide
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constant quotients at one retained leading-cancellation step

When the original dividend coefficient count does not exceed its divisor's
count, long division either stops or makes one same-degree cancellation.
Its actual quotient therefore evaluates to the same retained scalar at
every point; no alternative division result is constructed.
-/

public section

namespace Purelib.Polynomial.Dense.Basic.DensePolynomial

open Purelib.Algebra.Field

variable {K : Type*} [ExplicitField K] [DecidableEq K]

/-- Any stopped division loop retains its same original quotient accumulator at every fuel value. -/
private theorem divLoop_quotient_of_stopping (fuel : Nat) (first second accumulator : DensePolynomial K)
    (stopping : (second.isZero || first.isZero || decide (first.natDegree < second.natDegree)) = true) :
    (divLoop fuel first second accumulator).quotient = accumulator := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      rewrite [divLoop_succ, ite_eq_left stopping]
      rfl

/-- A quotient from an original non-increasing coefficient count is constant on all evaluations.

Zero inputs and the smaller-degree stopping branch retain the zero
quotient. Equal nonzero counts give one constant leading quotient; its
actual cancelled dividend has smaller count than the original divisor,
so the same recursive loop stops without another cancellation.
-/
theorem divMod_quotient_eval_constant (first second : DensePolynomial K)
    (counts : first.degreeCount ≤ second.degreeCount) (point : K) :
    (divMod first second).quotient.eval point = (divMod first second).quotient.eval 0 := by
  by_cases secondZero : second.isZero = true
  · have stopping : (second.normalize.isZero || first.normalize.isZero ||
        decide (first.normalize.natDegree < second.normalize.natDegree)) = true := by
      rewrite [isZero_normalize, secondZero]
      rfl
    have quotient : (divMod first second).quotient = 0 :=
      divLoop_quotient_of_stopping (first.degreeCount + 1) first.normalize second.normalize 0 stopping
    rewrite [quotient, eval_zero, eval_zero]
    rfl
  · have secondFalse := Purelib.Data.Bool.Decide.bool_eq_false_of_not_eq_true second.isZero secondZero
    by_cases firstZero : first.isZero = true
    · have stopping : (second.normalize.isZero || first.normalize.isZero ||
          decide (first.normalize.natDegree < second.normalize.natDegree)) = true := by
        rewrite [isZero_normalize, isZero_normalize, secondFalse, firstZero]
        rfl
      have quotient : (divMod first second).quotient = 0 :=
        divLoop_quotient_of_stopping (first.degreeCount + 1) first.normalize second.normalize 0 stopping
      rewrite [quotient, eval_zero, eval_zero]
      rfl
    · have firstFalse := Purelib.Data.Bool.Decide.bool_eq_false_of_not_eq_true first.isZero firstZero
      have firstCount := natDegree_add_one_eq_degreeCount firstFalse
      have secondCount := natDegree_add_one_eq_degreeCount secondFalse
      by_cases fewer : first.degreeCount < second.degreeCount
      · have smaller : first.natDegree < second.natDegree := by omega0
        have quotient := (divMod_of_natDegree_lt smaller).1
        rewrite [quotient, eval_zero, eval_zero]
        rfl
      · have sameCount : first.degreeCount = second.degreeCount := by omega0
        have sameDegree : first.natDegree = second.natDegree := by omega0
        let firstNormal := first.normalize
        let secondNormal := second.normalize
        have firstNormalized : firstNormal.normalize = firstNormal := normalize_normalize first
        have secondNormalized : secondNormal.normalize = secondNormal := normalize_normalize second
        have firstNormalFalse : firstNormal.isZero = false := (isZero_normalize first).trans firstFalse
        have secondNormalFalse : secondNormal.isZero = false := (isZero_normalize second).trans secondFalse
        have sameNormalDegree : firstNormal.natDegree = secondNormal.natDegree :=
          (natDegree_normalize first).trans (sameDegree.trans (natDegree_normalize second).symm)
        have sameNormalCount : firstNormal.degreeCount = secondNormal.degreeCount :=
          (degreeCount_normalize first).trans (sameCount.trans (degreeCount_normalize second).symm)
        let next := cancelLead firstNormal secondNormal
        have nextSmall : next.degreeCount < secondNormal.degreeCount :=
          (cancelLead_degreeCount_lt firstNormalFalse secondNormalFalse firstNormalized secondNormalized
            sameNormalDegree.ge).trans_eq sameNormalCount
        have nextStops : (secondNormal.isZero || next.isZero ||
            decide (next.natDegree < secondNormal.natDegree)) = true := by
          by_cases nextZero : next.isZero = true
          · rewrite [secondNormalFalse, nextZero]
            rfl
          · have nextFalse := Purelib.Data.Bool.Decide.bool_eq_false_of_not_eq_true next.isZero nextZero
            have nextCount := natDegree_add_one_eq_degreeCount nextFalse
            have normalCount := natDegree_add_one_eq_degreeCount secondNormalFalse
            have degreeSmall : next.natDegree < secondNormal.natDegree := by omega0
            rewrite [secondNormalFalse, nextFalse, decide_eq_true degreeSmall]
            rfl
        have notSmaller : ¬ firstNormal.natDegree < secondNormal.natDegree := by
          rewrite [sameNormalDegree]
          exact Nat.lt_irrefl _
        have continuing : (secondNormal.isZero || firstNormal.isZero ||
            decide (firstNormal.natDegree < secondNormal.natDegree)) ≠ true := by
          rewrite [secondNormalFalse, firstNormalFalse, decide_eq_false notSmaller]
          decide
        have quotient : (divMod first second).quotient = 0 + leadQuotient firstNormal secondNormal := by
          change (divLoop (first.degreeCount + 1) firstNormal secondNormal 0).quotient = _
          rewrite [divLoop_succ, ite_eq_right continuing]
          exact divLoop_quotient_of_stopping first.degreeCount next secondNormal
            (0 + leadQuotient firstNormal secondNormal) nextStops
        rewrite [quotient, eval_add, eval_add, eval_zero, eval_zero,
          eval_leadQuotient, eval_leadQuotient, sameNormalDegree, Nat.sub_self]
        ring1

/-- The same retained quotient's value at zero supplies the exact scalar signed-remainder step at every point.

The original evaluation equation is transported through its constant
quotient readback. The negated remainder is the original next signed-chain
member, and all endpoint zero readings are preserved.
-/
theorem divMod_constant_step_eval (first second : DensePolynomial K)
    (counts : first.degreeCount ≤ second.degreeCount) (point : K) :
    first.eval point + (-(divMod first second).remainder).eval point =
      (divMod first second).quotient.eval 0 * second.eval point := by
  have division := divMod_eval_equation first second point
  rewrite [divMod_quotient_eval_constant first second counts point] at division
  rewrite [← division, eval_neg]
  ring1

end Purelib.Polynomial.Dense.Basic.DensePolynomial

end
