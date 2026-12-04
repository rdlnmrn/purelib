module

public import Purelib.Polynomial.Dense.Bivariate.Resultant
public import Purelib.LinearAlgebra.PolynomialMatrix.Evaluation
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
public import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Data.Fin
import Purelib.Data.List.GetD
import Purelib.Data.List.Reverse
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Gaussian.WeightedSum
import Purelib.Polynomial.Dense.Bivariate.Gaussian.Ascending
import Purelib.Polynomial.Dense.Gaussian.Ascending
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Bézout cofactors from an evaluated Sylvester inverse

The first inverse column supplies two coefficient blocks. Each original
Sylvester column evaluates as a shifted outer polynomial at the same
parameter. The original scalar of the supplied inverse scales the
resulting Bézout identity.
-/

public section

namespace Purelib.Polynomial.Dense.Bivariate.Resultant

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Gaussian (sumFin_addCases)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List (getD getD_eq_default_of_length_le)
open Purelib.Data.List.Reverse (length_reverse reverse_reverse)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Matrix (matrix_eq_at)
open Purelib.LinearAlgebra.Matrix.Gaussian.WeightedSum (weighted_matrixVector)
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)
open Purelib.LinearAlgebra.Matrix.Multiplication
open Purelib.LinearAlgebra.PolynomialMatrix.Evaluation (evalMatrix evalMatrix_apply)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Ascending (polynomialFromLow eval_polynomialFromLow)
open Dense.Basic.DensePolynomial (eval_zero)

/-- A shifted coefficient column evaluates to the original polynomial times its shift monomial.

The displayed band may extend beyond the retained coefficient table.
Defaulted entries beyond the table contribute the original zero.
-/
private theorem columnPowerSum (polynomial : Basic.DenseBivariate Canonical) (outer parameter : Canonical)
    {size count degree : Nat} (width : size = count + degree) (column : Fin count)
    (lengthBound : polynomial.coeffs.length ≤ degree + 1) (entries : Fin size → Canonical)
    (readback : ∀ row : Fin size, entries row =
      if (column : Nat) ≤ (row : Nat) ∧ (row : Nat) ≤ (column : Nat) + degree
      then (outerCoeff polynomial ((row : Nat) - (column : Nat))).eval parameter else 0) :
    sumFin (fun row => entries row * outer ^ (row : Nat)) =
      outer ^ (column : Nat) * Basic.eval polynomial outer parameter := by
  let coefficients := polynomial.coeffs.reverse
  have lengthLe : coefficients.length ≤ degree + 1 :=
    (length_reverse polynomial.coeffs).trans_le lengthBound
  let suffix := size - ((column : Nat) + coefficients.length)
  have fits : (column : Nat) + coefficients.length ≤ size := by
    have columnBound := column.isLt
    omega0
  have full : (column : Nat) + coefficients.length + suffix = size := Nat.add_sub_of_le fits
  have shifted := Gaussian.Ascending.sumShifted_evalLow outer parameter (column : Nat) coefficients suffix
  rewrite [full] at shifted
  have evaluation : Gaussian.Ascending.evalLow coefficients outer parameter =
      Basic.eval polynomial outer parameter := by
    unfold Gaussian.Ascending.evalLow Basic.eval
    dsimp only [coefficients]
    rewrite [reverse_reverse]
    rfl
  refine (sumFin_congr ?_).trans (shifted.trans (congrArg (fun value => outer ^ (column : Nat) * value) evaluation))
  intro row
  rewrite [readback row]
  by_cases inTable : (column : Nat) ≤ (row : Nat) ∧ (row : Nat) < (column : Nat) + coefficients.length
  · have inBand : (column : Nat) ≤ (row : Nat) ∧ (row : Nat) ≤ (column : Nat) + degree :=
      ⟨inTable.1, by have upper := inTable.2; omega0⟩
    rewrite [ite_eq_left inBand, ite_eq_left inTable, outerCoeff]
    rfl
  · by_cases inBand : (column : Nat) ≤ (row : Nat) ∧ (row : Nat) ≤ (column : Nat) + degree
    · have beyond : coefficients.length ≤ (row : Nat) - (column : Nat) := by
        have notUpper : ¬ (row : Nat) < (column : Nat) + coefficients.length := fun inside => inTable ⟨inBand.1, inside⟩
        have lower := inBand.1
        omega0
      rewrite [ite_eq_left inBand, ite_eq_right inTable, outerCoeff]
      change (getD coefficients ((row : Nat) - (column : Nat)) 0).eval parameter * outer ^ (row : Nat) = 0
      rewrite [getD_eq_default_of_length_le _ _ _ beyond, eval_zero, zero_mul]
      rfl
    · rewrite [ite_eq_right inBand, ite_eq_right inTable, zero_mul]
      rfl

/-- The original evaluated left block retains each shift of the second polynomial. -/
theorem leftColumnPowerSum (f g : Basic.DenseBivariate Canonical) (m n : Nat)
    (shape : g.coeffs.length ≤ n + 1) (outer parameter : Canonical) (column : Fin m) :
    sumFin (fun row : Fin (m + n) =>
      evalMatrix parameter (sylvester f g m n) row (Fin.castAdd n column) * outer ^ (row : Nat)) =
      outer ^ (column : Nat) * Basic.eval g outer parameter := by
  refine columnPowerSum g outer parameter rfl column shape _ ?_
  intro row
  rewrite [evalMatrix_apply, sylvester_left_apply]
  by_cases inside : (column : Nat) ≤ (row : Nat) ∧ (row : Nat) ≤ (column : Nat) + n
  · rewrite [ite_eq_left inside, ite_eq_left inside]
    rfl
  · rewrite [ite_eq_right inside, ite_eq_right inside, eval_zero]
    rfl

/-- The original evaluated right block retains each shift of the first polynomial. -/
theorem rightColumnPowerSum (f g : Basic.DenseBivariate Canonical) (m n : Nat)
    (shape : f.coeffs.length ≤ m + 1) (outer parameter : Canonical) (column : Fin n) :
    sumFin (fun row : Fin (m + n) =>
      evalMatrix parameter (sylvester f g m n) row (Fin.natAdd m column) * outer ^ (row : Nat)) =
      outer ^ (column : Nat) * Basic.eval f outer parameter := by
  refine columnPowerSum f outer parameter (Nat.add_comm m n) column shape _ ?_
  intro row
  rewrite [evalMatrix_apply, sylvester_right_apply]
  by_cases inside : (column : Nat) ≤ (row : Nat) ∧ (row : Nat) ≤ (column : Nat) + m
  · rewrite [ite_eq_left inside, ite_eq_left inside]
    rfl
  · rewrite [ite_eq_right inside, ite_eq_right inside, eval_zero]
    rfl

/-- Extract the two coefficient blocks from column zero of the same retained Sylvester inverse.

The first polynomial multiplies the second input and the second polynomial
multiplies the first input, in the order of the original Sylvester blocks.
-/
def cofactors {f g : Basic.DenseBivariate Canonical} {m n : Nat} {parameter : Canonical}
    (inverse : ScaledInverse (evalMatrix parameter (sylvester f g m n))) (positive : 0 < m + n) :
    CoefficientPolynomial × CoefficientPolynomial :=
  let first : Fin (m + n) := ⟨0, positive⟩
  (polynomialFromLow m (fun column => inverse.inverse (Fin.castAdd n column) first),
    polynomialFromLow n (fun column => inverse.inverse (Fin.natAdd m column) first))

/-- The retained Sylvester inverse gives a Bézout identity with its actual original scalar.

The input outer tables may be shorter than their displayed degree bounds.
The two computed cofactors use the same original inverse at the same
parameter. This identity also holds when its retained scalar vanishes.
-/
theorem cofactors_identity {f g : Basic.DenseBivariate Canonical} {m n : Nat} {parameter : Canonical}
    (inverse : ScaledInverse (evalMatrix parameter (sylvester f g m n))) (positive : 0 < m + n)
    (leftShape : f.coeffs.length ≤ m + 1) (rightShape : g.coeffs.length ≤ n + 1) (outer : Canonical) :
    (cofactors inverse positive).1.eval outer * Basic.eval g outer parameter +
      (cofactors inverse positive).2.eval outer * Basic.eval f outer parameter = inverse.scalar := by
  let matrix := evalMatrix parameter (sylvester f g m n)
  let first : Fin (m + n) := ⟨0, positive⟩
  let column := vectorOfFn (fun index => inverse.inverse index first)
  let weights := vectorOfFn (fun row : Fin (m + n) => outer ^ (row : Nat))
  have action (row : Fin (m + n)) :
      matrixVector matrix column row = if row = first then inverse.scalar else 0 :=
    (matrixVector_column_eq_mul_apply matrix inverse.inverse row first).trans
      ((matrix_eq_at inverse.right_identity row first).trans (scaleIdentity_apply _ _ _))
  have weighted :
      sumFin (fun row => matrixVector matrix column row * weights row) = inverse.scalar := by
    calc
      _ = sumFin (fun row : Fin (m + n) => if row = first then inverse.scalar * outer ^ (row : Nat) else 0) := by
        apply sumFin_congr
        intro row
        rewrite [action, vectorOfFn_apply]
        by_cases same : row = first
        · rewrite [ite_eq_left same, ite_eq_left same]
          rfl
        · rewrite [ite_eq_right same, ite_eq_right same, zero_mul]
          rfl
      _ = inverse.scalar := (sumFin_ite_eq first _).trans (by
        change inverse.scalar * outer ^ (0 : Nat) = inverse.scalar
        rewrite [pow_zero, mul_one]
        rfl)
  let leftTerm (index : Fin m) :=
    (inverse.inverse (Fin.castAdd n index) first * outer ^ (index : Nat)) * Basic.eval g outer parameter
  let rightTerm (index : Fin n) :=
    (inverse.inverse (Fin.natAdd m index) first * outer ^ (index : Nat)) * Basic.eval f outer parameter
  have columns :
      sumFin (fun index : Fin (m + n) =>
        sumFin (fun row => matrix row index * weights row) * column index) =
      sumFin leftTerm + sumFin rightTerm := by
    refine (sumFin_congr ?_).trans (sumFin_addCases leftTerm rightTerm)
    intro index
    rcases Data.Fin.addCases_split index with ⟨left, rfl⟩ | ⟨right, rfl⟩
    · have readColumn :
          sumFin (fun row => matrix row (Fin.castAdd n left) * weights row) =
            outer ^ (left : Nat) * Basic.eval g outer parameter :=
        (sumFin_congr (fun row => congrArg (fun value => matrix row (Fin.castAdd n left) * value)
          (vectorOfFn_apply _ row))).trans (leftColumnPowerSum f g m n rightShape outer parameter left)
      rewrite [Data.Fin.addCases_left, readColumn, vectorOfFn_apply]
      unfold leftTerm
      ring1
    · have readColumn :
          sumFin (fun row => matrix row (Fin.natAdd m right) * weights row) =
            outer ^ (right : Nat) * Basic.eval f outer parameter :=
        (sumFin_congr (fun row => congrArg (fun value => matrix row (Fin.natAdd m right) * value)
          (vectorOfFn_apply _ row))).trans (rightColumnPowerSum f g m n leftShape outer parameter right)
      rewrite [Data.Fin.addCases_right, readColumn, vectorOfFn_apply]
      unfold rightTerm
      ring1
  calc
    _ = sumFin leftTerm + sumFin rightTerm := by
      unfold cofactors leftTerm rightTerm
      dsimp only
      rewrite [eval_polynomialFromLow, eval_polynomialFromLow, sumFin_mul_right, sumFin_mul_right]
      rfl
    _ = _ := columns.symm.trans ((weighted_matrixVector matrix column weights).symm.trans weighted)

end Purelib.Polynomial.Dense.Bivariate.Resultant

end
