module

import Purelib.Curves.Superelliptic.Differentials.Polynomial.Probes
public import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Segment
public import Purelib.LinearAlgebra.Matrix.Rectangular
import Purelib.Algebra.FiniteSum.Family
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Family

/-! # Rectangular evaluation of the original differential coefficients on fixed probes -/

namespace Purelib.Curves.Superelliptic.Curve

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.LinearAlgebra.Matrix (Rectangular)
open Purelib.Polynomial.Dense.Gaussian (NonzeroEvaluation)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- The rectangular cleared-monomial evaluation at the fixed affine probes and supplied ordered sheet readings.

Each row is one original base/sheet occurrence in base-first order. Each
column is the original consecutive differential index of the same curve.
-/
public def probeMatrix (curve : Curve sheets DegreeShape) (origin direction : Canonical)
    (sheet : Fin curve.differentialDimension → Fin (sheets - 1) → Canonical) :
    Rectangular Canonical (Family.total curve.differentialDimension (fun _ => sheets - 1))
      curve.differentialDimension :=
  let points := NonzeroEvaluation.segmentPoint origin direction curve.differentialDimension
  Rectangular.ofFn fun sample index =>
    let location := Family.decode curve.differentialDimension (fun _ => sheets - 1) sample
    let differential := Differential.ofIndex curve index
    points location.1 ^ differential.exponent *
      sheet location.1 location.2 ^ (sheets - 1 - differential.denominatorPower)

/-- Acting by the fixed probe matrix reads the actual cached cleared polynomial at the original base and sheet. -/
public theorem RowPolynomials.probeMatrix_apply (rows : curve.RowPolynomials coefficients)
    (origin direction : Canonical)
    (sheet : Fin curve.differentialDimension → Fin (sheets - 1) → Canonical)
    (probe : Fin curve.differentialDimension) (root : Fin (sheets - 1)) :
    (curve.probeMatrix origin direction sheet).apply coefficients
      (Family.encode curve.differentialDimension (fun _ => sheets - 1) ⟨probe, root⟩) =
      (curve.clearedPolynomial coefficients rows
        (NonzeroEvaluation.segmentPoint origin direction curve.differentialDimension probe)).eval
        (sheet probe root) := by
  let point := NonzeroEvaluation.segmentPoint origin direction curve.differentialDimension probe
  let value := sheet probe root
  let sizes := fun row => curve.differentialCount (row + 1)
  let entries (row : Fin (sheets - 1)) (index : Fin (sizes row.val)) :=
    coefficients (Differential.ofFamily curve row index).index *
      point ^ index.val * value ^ (sheets - 1 - (row.val + 1))
  have fixed := Family.decode_encode curve.differentialDimension (fun _ => sheets - 1) ⟨probe, root⟩
  rw [Rectangular.apply_at]
  calc
    _ = sumFin (fun index =>
        entries (Family.decode (sheets - 1) sizes index).1 (Family.decode (sheets - 1) sizes index).2) := by
      apply sumFin_congr
      intro index
      unfold probeMatrix
      rw [Rectangular.ofFn_apply, fixed]
      change (point ^ (Differential.ofIndex curve index).exponent *
        value ^ (sheets - 1 - (Differential.ofIndex curve index).denominatorPower)) * coefficients index =
          (coefficients (Family.encode (sheets - 1) sizes (Family.decode (sheets - 1) sizes index)) *
            point ^ (Differential.ofIndex curve index).exponent) *
              value ^ (sheets - 1 - (Differential.ofIndex curve index).denominatorPower)
      have encoded : Family.encode (sheets - 1) sizes (Family.decode (sheets - 1) sizes index) = index :=
        Family.encode_decode (sheets - 1) sizes index
      have coefficient := congrArg (fun member : Fin curve.differentialDimension => coefficients member) encoded
      calc
        _ = coefficients index * (point ^ (Differential.ofIndex curve index).exponent *
              value ^ (sheets - 1 - (Differential.ofIndex curve index).denominatorPower)) := mul_comm _ _
        _ = _ := (mul_assoc _ _ _).symm.trans (congrArg (fun entry =>
          entry * point ^ (Differential.ofIndex curve index).exponent *
            value ^ (sheets - 1 - (Differential.ofIndex curve index).denominatorPower)) coefficient.symm)
    _ = sumFin (fun row => sumFin (entries row)) := sumFin_family (sheets - 1) sizes entries
    _ = _ := by
      rw [curve.clearedPolynomial_eval]
      apply sumFin_congr
      intro row
      rw [curve.rowPolynomial_eval, ← sumFin_mul_right]

/-- The original rectangular probe matrix has trivial kernel at any common set of distinct sheet readings. -/
public theorem RowPolynomials.probeMatrix_kernel_trivial (rows : curve.RowPolynomials coefficients)
    (origin direction : Canonical) (nonconstant : direction ≠ 0)
    (sheet : Fin curve.differentialDimension → Fin (sheets - 1) → Canonical)
    (distinct : ∀ probe, Function.Injective (sheet probe))
    (kernel : ∀ row, (curve.probeMatrix origin direction sheet).apply coefficients row = 0)
    (index : Fin curve.differentialDimension) : coefficients index = 0 :=
  rows.coefficient_zero_of_probe_samples_zero origin direction nonconstant sheet distinct (fun probe root =>
    (rows.probeMatrix_apply origin direction sheet probe root).symm.trans (kernel _)) index

end Purelib.Curves.Superelliptic.Curve
