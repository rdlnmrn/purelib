module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Specialization
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.List.Map

/-! Monic outer shape of the actual characteristic family. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.List

private abbrev Coefficient := Basic.CoefficientPolynomial Canonical

private def readings (coefficients : List Coefficient) (parameter : Canonical) : List Canonical :=
  (coefficients.map fun coefficient => coefficient.eval parameter).dropWhile (fun value => decide (value = 0))

private theorem outer_shape (degree : Nat) : ∀ (coefficients : List Coefficient),
    (∀ parameter, (readings coefficients parameter).length = degree + 1 ∧
      (readings coefficients parameter).headD 0 = 1) →
    ∃ head tail, coefficients.dropWhile (fun coefficient => coefficient.isZero) = head :: tail ∧
      tail.length = degree ∧ ∀ parameter, head.eval parameter = 1
  | [], valid => by
      have count := (valid 0).1
      change 0 = degree + 1 at count
      exact ((Nat.succ_ne_zero degree) count.symm).elim
  | head :: tail, valid => by
      by_cases enough : degree + 1 ≤ tail.length
      · have zero : ∀ parameter, head.eval parameter = 0 := by
          intro parameter
          by_cases same : head.eval parameter = 0
          · exact same
          · have count := (valid parameter).1
            change ((head.eval parameter :: tail.map (fun coefficient => coefficient.eval parameter)).dropWhile
              (fun value => decide (value = 0))).length = degree + 1 at count
            rw [DropWhile.cons_of_false (fun value : Canonical => decide (value = 0)) _ _
              (decide_eq_false same)] at count
            rw [List.length_cons, Purelib.Data.List.Map.length_map] at count
            have tailEq : tail.length = degree := Nat.add_right_cancel count
            rw [tailEq] at enough
            exact ((Nat.not_succ_le_self degree) enough).elim
        have zeroTest := Gaussian.Extensionality.isZero_of_eval_eq_zero head zero
        have tailValid : ∀ parameter, (readings tail parameter).length = degree + 1 ∧
            (readings tail parameter).headD 0 = 1 := by
          intro parameter
          have property := valid parameter
          change ((head.eval parameter :: tail.map (fun coefficient => coefficient.eval parameter)).dropWhile
            (fun value => decide (value = 0))).length = degree + 1 ∧
            ((head.eval parameter :: tail.map (fun coefficient => coefficient.eval parameter)).dropWhile
              (fun value => decide (value = 0))).headD 0 = 1 at property
          rw [DropWhile.cons_of_true (fun value : Canonical => decide (value = 0)) _ _
            (decide_eq_true (zero parameter))] at property
          exact property
        obtain ⟨leading, rest, shape, length, one⟩ := outer_shape degree tail tailValid
        refine ⟨leading, rest, ?_, length, one⟩
        rw [DropWhile.cons_of_true _ _ _ zeroTest, shape]
      · have tailLength : tail.length = degree := by
          have count := (valid 0).1
          have bound := DropWhile.length_le (fun value : Canonical => decide (value = 0))
            ((head :: tail).map (fun coefficient => coefficient.eval 0))
          change (readings (head :: tail) 0).length ≤ _ at bound
          rw [count, Purelib.Data.List.Map.length_map, List.length_cons] at bound
          apply Nat.le_antisymm
          · exact Nat.le_of_lt_succ (Nat.lt_of_not_ge enough)
          · exact Nat.le_of_succ_le_succ bound
        have one : ∀ parameter, head.eval parameter = 1 := by
          intro parameter
          have property := valid parameter
          change ((head.eval parameter :: tail.map (fun coefficient => coefficient.eval parameter)).dropWhile
            (fun value => decide (value = 0))).length = degree + 1 ∧
            ((head.eval parameter :: tail.map (fun coefficient => coefficient.eval parameter)).dropWhile
              (fun value => decide (value = 0))).headD 0 = 1 at property
          by_cases zero : head.eval parameter = 0
          · rw [DropWhile.cons_of_true (fun value : Canonical => decide (value = 0)) _ _
              (decide_eq_true zero)] at property
            have bound := DropWhile.length_le (fun value : Canonical => decide (value = 0))
              (tail.map fun coefficient => coefficient.eval parameter)
            rw [Purelib.Data.List.Map.length_map, tailLength] at bound
            have impossible : degree + 1 ≤ degree := property.1.symm ▸ bound
            exact ((Nat.not_succ_le_self degree) impossible).elim
          · rw [DropWhile.cons_of_false (fun value : Canonical => decide (value = 0)) _ _
              (decide_eq_false zero)] at property
            exact property.2
        have nonzero : head.eval 0 ≠ 0 := by
          rw [one 0]
          exact Purelib.Data.Gaussian.BoundaryCanonical.one_ne_zero
        have retained := DensePolynomial.isZero_false_of_eval_ne nonzero
        refine ⟨head, tail, ?_, tailLength, one⟩
        exact DropWhile.cons_of_false _ _ _ retained

/-- Outer normalization of the actual characteristic family has its monic degree shape.

The retained head and tail are the original coefficient polynomials after the
existing outer zero-prefix scan. The head evaluates to one at every Gaussian
parameter and the tail has exactly the matrix dimension's number of entries. -/
theorem characteristic_outer_monic {n : Nat} (entries : PolynomialMatrix.Basic.Matrix Canonical n) :
    ∃ head tail, (Bivariate.Basic.normalizeOuter (polynomial entries)).coeffs = head :: tail ∧
      tail.length = n ∧ ∀ parameter, head.eval parameter = 1 := by
  apply outer_shape n (polynomial entries).coeffs
  intro parameter
  let p := Bivariate.Specialization.atInner parameter (polynomial entries)
  have leading := specialization_monicLeading entries parameter
  have count := leading.count_eq
  have coefficient := leading.coefficient_eq
  change p.normalize.normalize.coeffs.length = n + 1 at count
  rw [DensePolynomial.normalize_normalize] at count
  change p.normalize.normalize.coeffs.headD 0 = 1 at coefficient
  rw [DensePolynomial.normalize_normalize] at coefficient
  exact ⟨count, coefficient⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
