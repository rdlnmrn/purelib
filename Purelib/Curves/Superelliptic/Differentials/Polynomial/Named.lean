module

import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison

import Purelib.Approximation.Gaussian.Coherent.FiniteSum

public import Purelib.Curves.Superelliptic.Differentials.Combination
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.Power
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Data.Fin.Family
import Purelib.Data.List.OfFn.Reverse
import Purelib.Tactic.QuotientFreeOmega

/-!
# Named evaluation of the original cleared differential rows

Each saved descending row is evaluated at the same named base coordinate.
Its complementary power uses the same named sheet coordinate. The
ordered row sum agrees with the complete original monomial enumeration.
-/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib.Approximation.Gaussian
open Name.Coherent
open Name.Coherent.CoherentNamed
open Name.Coherent.Arithmetic.Product
open Equivalence
open Coherent.Additive.Sum
open Coherent.FiniteSum
open Purelib.Data.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.OfFn
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- A finite named sum agrees with its reversal. -/
private def sumNamed_reverse : {count : Nat} → (values : Fin count → CoherentNamed) →
    NamedEquivalent (sumNamed (fun index => values index.rev)).name (sumNamed values).name
  | 0, _ => NamedEquivalent.refl _
  | count + 1, values => by
      let reversed := fun index : Fin (count + 1) => values index.rev
      let tail := fun index : Fin count => values index.succ
      let prefixTerms := fun index : Fin count => reversed index.castSucc
      have prefixEq := sumNamed_respects prefixTerms (fun index => tail index.rev) (by
        intro index
        have same : index.castSucc.rev = index.rev.succ := by
          apply Fin.ext
          have bound := index.isLt
          change count + 1 - (index.val + 1) = count - (index.val + 1) + 1
          omega0
        exact (NamedEquivalent.refl _).transport rfl
          (congrArg (fun entry => (values entry).name) same))
      have lastEq : (Fin.last count).rev = (0 : Fin (count + 1)) := by
        apply Fin.ext
        exact Nat.sub_self _
      let emptyTail := sumNamed (fun index : Fin 0 => reversed (Fin.natAdd count index.succ))
      have lastRead : NamedEquivalent
          (sumNamed (fun index : Fin 1 => reversed (Fin.natAdd count index))).name (values 0).name :=
        (Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
          (reversed (Fin.last count)) (values 0) emptyTail (Coherence.exact 0)
          ((NamedEquivalent.refl _).transport rfl (congrArg (fun entry => (values entry).name) lastEq))
          Geometric.Coherent.Comparison.geometricZero_equivalent_exact).trans
            (Arithmetic.Add.coherentAdd_zero_right (values 0))
      exact (sumNamed_append count 1 reversed).trans
        ((Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
          (sumNamed prefixTerms) (sumNamed tail) _ _ (prefixEq.trans (sumNamed_reverse tail)) lastRead).trans
          (Arithmetic.Add.coherentAdd_comm (sumNamed tail) (values 0)))

/-- Named Horner evaluation of one saved row is the sum of its original coefficient and base-power occurrences. -/
private def row_equivalent (rows : curve.RowPolynomials coefficients) (row : Fin (sheets - 1))
    (base : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (rows.val row) base).name
      (sumNamed (fun index : Fin (curve.differentialCount (row.val + 1)) =>
        CoherentNamed.mul (Coherence.exact (coefficients (Differential.ofFamily curve row index).index))
          (Power.namedPower base index.val))).name := by
  let entries := fun index : Fin (curve.differentialCount (row.val + 1)) =>
    coefficients (Differential.ofFamily curve row index).index
  let terms := fun index : Fin (curve.differentialCount (row.val + 1)) =>
    CoherentNamed.mul (Coherence.exact (entries index)) (Power.namedPower base index.val)
  have table := (congrArg Basic.DensePolynomial.coeffs (rows.row_eq row)).trans
    ((curve.rowPolynomial_coeffs coefficients row).trans (reverse_ofFn entries))
  have reversed := sumNamed_respects
    (fun index : Fin (curve.differentialCount (row.val + 1)) =>
      CoherentNamed.mul (Coherence.exact (entries index.rev))
        (Power.namedPower base (curve.differentialCount (row.val + 1) - 1 - index.val)))
    (fun index => terms index.rev) (by
      intro index
      have power : curve.differentialCount (row.val + 1) - 1 - index.val = index.rev.val := by
        change _ = curve.differentialCount (row.val + 1) - (index.val + 1)
        omega0
      exact (NamedEquivalent.refl _).transport rfl
        (congrArg (fun exponent =>
          (CoherentNamed.mul (Coherence.exact (entries index.rev)) (Power.namedPower base exponent)).name) power))
  exact (Horner.polynomialEval_ofFn (rows.val row) base (fun index => entries index.rev) table).trans
    (reversed.trans (sumNamed_reverse terms))

/-- Evaluate every saved row at the given base name with its own complementary power of the same sheet.

The complete denominator family includes empty rows, with one Horner
evaluation per supplied row. The polynomial expression needs no sheet
apartness, so the sheet may be zero.
-/
public def clearedCoefficient (rows : curve.RowPolynomials coefficients)
    (base sheet : CoherentNamed) : CoherentNamed :=
  sumNamed fun row : Fin (sheets - 1) =>
    CoherentNamed.mul (Horner.polynomialEval (rows.val row) base)
      (Power.namedPower sheet (sheets - 1 - (row.val + 1)))

/-- The same saved named row evaluation agrees with the original complete cleared monomial combination. -/
public def clearedCoefficient_equivalent_combination (rows : curve.RowPolynomials coefficients)
    (base sheet : CoherentNamed) :
    NamedEquivalent (rows.clearedCoefficient base sheet).name
      (curve.clearedCoefficientCombination (fun index => Coherence.exact (coefficients index)) base sheet).name := by
  let sizes := fun row => curve.differentialCount (row + 1)
  let terms := fun index : Fin curve.differentialDimension =>
    CoherentNamed.mul (Coherence.exact (coefficients index))
      (CoherentNamed.mul (Power.namedPower base (Differential.ofIndex curve index).exponent)
        (Power.namedPower sheet (sheets - 1 - (Differential.ofIndex curve index).denominatorPower)))
  let combined := curve.clearedCoefficientCombination (fun index => Coherence.exact (coefficients index)) base sheet
  have actual : NamedEquivalent combined.name (sumNamed terms).name :=
    (NamedEquivalent.refl _).transport rfl (congrArg CoherentNamed.name
      (curve.clearedCoefficientCombination_eq_sum (fun index => Coherence.exact (coefficients index)) base sheet))
  have collapsed := sumNamed_respects
    (fun row : Fin (sheets - 1) =>
      sumNamed fun index : Fin (sizes row.val) => terms (Family.encode (sheets - 1) sizes ⟨row, index⟩))
    (fun row => CoherentNamed.mul (Horner.polynomialEval (rows.val row) base)
      (Power.namedPower sheet (sheets - 1 - (row.val + 1)))) (by
      intro row
      let factor := Power.namedPower sheet (sheets - 1 - (row.val + 1))
      let rowTerms := fun index : Fin (sizes row.val) =>
        CoherentNamed.mul (Coherence.exact (coefficients (Differential.ofFamily curve row index).index))
          (Power.namedPower base index.val)
      have entries := sumNamed_respects
        (fun index : Fin (sizes row.val) => terms (Family.encode (sheets - 1) sizes ⟨row, index⟩))
        (fun index => CoherentNamed.mul (rowTerms index) factor) (by
          intro index
          let differential := Differential.ofFamily curve row index
          let coefficient := Coherence.exact (coefficients differential.index)
          have same := Differential.ofIndex_eq differential
          have exponent := (congrArg Differential.exponent same).trans
            (Differential.ofFamily_exponent curve row index)
          have denominator := (congrArg Differential.denominatorPower same).trans
            (Differential.ofFamily_denominatorPower curve row index)
          have namedTerms := congrArg₂ (fun first last =>
            (CoherentNamed.mul coefficient (CoherentNamed.mul (Power.namedPower base first)
              (Power.namedPower sheet (sheets - 1 - last)))).name) exponent denominator
          exact ((NamedEquivalent.refl _).transport rfl namedTerms).trans
            (Laws.coherentMul_assoc coefficient (Power.namedPower base index.val) factor).symm)
      exact entries.trans ((sumNamed_mul_right rowTerms factor).symm.trans
        (Congruence.coherentMul_respects (sumNamed rowTerms) (Horner.polynomialEval (rows.val row) base)
          factor factor (row_equivalent rows row base).symm (NamedEquivalent.refl _))))
  exact (actual.trans ((sumNamed_family (sheets - 1) sizes terms).trans collapsed)).symm

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
