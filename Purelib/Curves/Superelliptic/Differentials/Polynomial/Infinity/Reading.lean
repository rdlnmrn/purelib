module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity
import Purelib.Algebra.FiniteSum.Family
import Purelib.Data.Fin.Family

/-! # Scalar equality of the original ordered and weighted infinity readings -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.InfinityRows

open Purelib.Data.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Fin

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}

/-- Read the same weighted infinity density through its complete original legal-index sum.

The actual scalar parameter and reciprocal unit are supplied readings.
The weighted polynomials retain every original signed numerator and
each denominator family is expanded at its unchanged power.
-/
public theorem reciprocalReading_eq_index_sum (weighted : rows.InfinityRows) (parameter inverseUnit : Canonical) :
    sumFin (fun row => (weighted.val row).eval parameter * inverseUnit ^ (row.val + 1)) =
      sumFin (fun index : Fin curve.differentialDimension =>
        let differential := Differential.ofIndex curve index
        (coefficients index * (-(curve.infinityBasePower : Canonical) * parameter ^ differential.infinityOrder)) *
          inverseUnit ^ differential.denominatorPower) := by
  let size := fun family => curve.differentialCount (family + 1)
  let numerator (differential : Differential curve) :=
    coefficients differential.index * (-(curve.infinityBasePower : Canonical) * parameter ^ differential.infinityOrder)
  let terms (row : Fin (sheets - 1)) (index : Fin (size row.val)) :=
    numerator (Differential.ofFamily curve row index) * inverseUnit ^ (row.val + 1)
  have expand (row : Fin (sheets - 1)) :
      (weighted.val row).eval parameter * inverseUnit ^ (row.val + 1) = sumFin (terms row) :=
    (congrArg (· * inverseUnit ^ (row.val + 1)) (weighted.eval row parameter)).trans
      (sumFin_mul_right (fun index => numerator (Differential.ofFamily curve row index))
        (inverseUnit ^ (row.val + 1))).symm
  have indexed (index : Fin curve.differentialDimension) :
      let atIndex := Family.decode (sheets - 1) size index
      terms atIndex.1 atIndex.2 =
        (coefficients index *
          (-(curve.infinityBasePower : Canonical) * parameter ^ (Differential.ofIndex curve index).infinityOrder)) *
        inverseUnit ^ (Differential.ofIndex curve index).denominatorPower := by
    let atIndex := Family.decode (sheets - 1) size index
    let original := Differential.ofFamily curve atIndex.1 atIndex.2
    have originalIndex : original.index = index := Family.encode_decode (sheets - 1) size index
    have same := (Differential.ofIndex_eq original).symm.trans (congrArg (Differential.ofIndex curve) originalIndex)
    have count := (Differential.ofFamily_denominatorPower curve atIndex.1 atIndex.2).symm
    exact (congrArg (numerator original * ·) (congrArg (inverseUnit ^ ·) count)).trans
      (congrArg (fun differential : Differential curve =>
        numerator differential * inverseUnit ^ differential.denominatorPower) same)
  exact (sumFin_congr expand).trans ((sumFin_family (sheets - 1) size terms).symm.trans (sumFin_congr indexed))

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.InfinityRows
