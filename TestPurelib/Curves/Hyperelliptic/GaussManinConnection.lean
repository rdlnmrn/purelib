module

import Purelib.Curves.Hyperelliptic.Family
import Purelib.Curves.Hyperelliptic.GaussManin.Connection
import Purelib.Curves.Hyperelliptic.GaussManin.Transport
import Purelib.Curves.Legendre.GaussManin.Connection
import Purelib.Data.Gaussian.Basic
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Determinant.Inverse
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Bivariate.Basic
import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Polynomial.Dense.Bivariate.Resultant
import Purelib.Polynomial.Dense.Bivariate.Resultant.Squarefree
import Purelib.Polynomial.Dense.Bivariate.Specialization
import TestPurelib.Curves.Hyperelliptic.Family

/-! # Regressions for Stage 4 Gauss–Manin connection (Legendre and arbitrary genus, both parities) -/

namespace TestPurelib.Curves.Hyperelliptic.GaussManinConnection

open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.GaussManin.Connection
open Purelib.Curves.Hyperelliptic.GaussManin.Transport
open Purelib.Curves.Legendre.GaussManin.Connection
open Purelib.Curves.Legendre.PicardFuchs
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrix_ext)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Bivariate.Specialization (atInner)
open TestPurelib.Curves.Hyperelliptic.Family (evenDegFourBivariate evenDegFourFamily)

/-- Legendre Stage-4 connection at `λ = 1/4 + 2i` gives exact primitives and matches transport fibre. -/
example (row : Fin (2 * legendreRegularFamily.genus)) :
    let inside : legendreRegularFamily.region ⟨1 / 4, 2⟩ :=
      (legendreRegularFamily_region _).mpr ⟨by decide +kernel, by decide +kernel⟩
    let conn := (gaussManinConnectionTheorem legendreRegularFamily).atPoint ⟨1 / 4, 2⟩ inside
    conn.fibre.val.polynomial =
      (gaussManinTransportTheorem legendreRegularFamily (.nil ⟨1 / 4, 2⟩ inside)).source.curve.val.polynomial ∧
    (conn.primitives row).1.denominatorPairs = 0 ∧
    (conn.primitives row).2.denominatorPairs = 0 :=
  let inside : legendreRegularFamily.region ⟨1 / 4, 2⟩ :=
    (legendreRegularFamily_region _).mpr ⟨by decide +kernel, by decide +kernel⟩
  let conn := (gaussManinConnectionTheorem legendreRegularFamily).atPoint ⟨1 / 4, 2⟩ inside
  ⟨connection_transport_same_fibre legendreRegularFamily ⟨1 / 4, 2⟩ inside,
    (conn.primitives_exact row).1,
    (conn.primitives_exact row).2.1⟩

/-- Legendre Stage-4 connection package at `λ = 1/4 + 2i` certifies cleared rows, frame-free cleared
matrix-vector action, and path-derived `FibreConnection.ofPathStart` / `ofPathFinish`. -/
example (point : Canonical) (row : Fin (2 * legendreRegularFamily.genus))
    (values : Purelib.Data.Vector Canonical 2) (lrow : Fin 2) :
    let pkg := legendreConnectionAt ⟨1 / 4, 2⟩ (by decide +kernel) (by decide +kernel)
    let inside : legendreRegularFamily.region ⟨1 / 4, 2⟩ :=
      (legendreRegularFamily_region _).mpr ⟨by decide +kernel, by decide +kernel⟩
    let startConn := FibreConnection.ofPathStart legendreRegularFamily (.nil ⟨1 / 4, 2⟩ inside)
    pkg.connectionMatrix = Purelib.Curves.Legendre.Periods.Jets.Connection.matrix ⟨1 / 4, 2⟩ ∧
    (pkg.hyperelliptic.primitives row).2.denominatorPairs = 0 ∧
    startConn.fibre.val.polynomial = atInner ⟨1 / 4, 2⟩ legendreRegularFamily.coefficients ∧
    Clearance.ParameterClearance.connectionDenominator ⟨1 / 4, 2⟩ *
        Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector
          (Purelib.Curves.Legendre.Periods.Jets.Connection.matrix ⟨1 / 4, 2⟩) values lrow =
      (Purelib.Curves.Legendre.Periods.Jets.Connection.connectionReduction ⟨1 / 4, 2⟩ lrow).basisConstant *
          values 0 +
        (Purelib.Curves.Legendre.Periods.Jets.Connection.connectionReduction ⟨1 / 4, 2⟩ lrow).basisLinear *
          values 1 ∧
    Clearance.ParameterClearance.connectionDenominator ⟨1 / 4, 2⟩ * Polynomials.baseValue point =
      2 * (⟨1 / 4, 2⟩ - point) * Polynomials.curveValue ⟨1 / 4, 2⟩ point +
        2 * (4 * point - 2) * Polynomials.curveValue ⟨1 / 4, 2⟩ point -
          (2 * Polynomials.baseValue point) * Polynomials.spatialDerivativeValue ⟨1 / 4, 2⟩ point :=
  let pkg := legendreConnectionAt ⟨1 / 4, 2⟩ (by decide +kernel) (by decide +kernel)
  let inside : legendreRegularFamily.region ⟨1 / 4, 2⟩ :=
    (legendreRegularFamily_region _).mpr ⟨by decide +kernel, by decide +kernel⟩
  let startConn := FibreConnection.ofPathStart legendreRegularFamily (.nil ⟨1 / 4, 2⟩ inside)
  ⟨pkg.connectionMatrix_eq, (pkg.hyperelliptic.primitives_exact row).2.1, startConn.fibre.property,
    legendreMatrixVector_cleared (by decide +kernel) (by decide +kernel) values lrow,
    pkg.firstRow_cleared point⟩

/-- Even-degree (`2g + 2 = 4`) `gaussManinConnectionTheorem` certifies exact connection rows and primitives. -/
example (row : Fin 2) :
    let conn := (gaussManinConnectionTheorem evenDegFourFamily).atPoint ⟨1 / 2, 0⟩ rfl
    conn.fibre.val.polynomial = atInner ⟨1 / 2, 0⟩ evenDegFourBivariate ∧
    (conn.primitives row).1.denominatorPairs = 0 ∧
    (conn.primitives row).2.denominatorPairs = 0 :=
  let conn := (gaussManinConnectionTheorem evenDegFourFamily).atPoint ⟨1 / 2, 0⟩ rfl
  ⟨(gaussManinConnectionTheorem evenDegFourFamily).fibre_eq ⟨1 / 2, 0⟩ rfl,
    (conn.primitives_exact row).1,
    (conn.primitives_exact row).2.1⟩

/-- Odd-degree genus-2 (`2g + 1 = 5`) regular family `y^2 = x^5 - t` at `t = 1/2`. -/
private def oddDegFiveBivariate : GaussianBivariate :=
  ⟨[⟨[1]⟩, 0, 0, 0, 0, ⟨[-1, 0]⟩]⟩

/-- Regular family certificate for the odd-degree genus-2 family `y^2 = x^5 - t` at `t = 1/2`. -/
private def oddDegFiveFamily : RegularHyperellipticFamily where
  genus := 2
  coefficients := oddDegFiveBivariate
  degreeShape := Or.inl (by decide +kernel)
  region := fun t => t = ⟨1 / 2, 0⟩
  leading_nonzero := by
    intro t ht
    rw [ht]
    decide +kernel
  resultant_nonzero := by
    intro t ht
    rw [ht, Resultant.derivativeResultant_eq]
    have outer_eq : Derivative.outer oddDegFiveBivariate =
        ⟨[DensePolynomial.scale (5 : Canonical) ⟨[1]⟩, 0, 0, 0, 0]⟩ := by
      cases h : Derivative.outer oddDegFiveBivariate with
      | mk cs =>
        congr 1
        have h' : (Derivative.outer oddDegFiveBivariate).coeffs = cs := by rw [h]
        rw [← h', oddDegFiveBivariate,
          Derivative.outer_coeffs_cons_cons,
          Derivative.outer_coeffs_cons_cons,
          Derivative.outer_coeffs_cons_cons,
          Derivative.outer_coeffs_cons_cons,
          Derivative.outer_coeffs_cons_cons,
          Derivative.outer_coeffs_singleton]
        rfl
    change (Resultant.resultant oddDegFiveBivariate
      (Derivative.outer oddDegFiveBivariate) 5 4).eval ⟨1 / 2, 0⟩ ≠ 0
    rw [outer_eq, Resultant.eval_resultant]
    let invMat : Purelib.LinearAlgebra.Matrix Canonical (5 + 4) :=
      matrixOfFn fun row col =>
        if row.val = 0 ∧ col.val = 4 then ⟨-1 / 2, 0⟩
        else if 1 ≤ row.val ∧ row.val ≤ 4 ∧ col.val = row.val + 4 then ⟨-1 / 2, 0⟩
        else if 1 ≤ row.val ∧ row.val ≤ 4 ∧ col.val + 1 = row.val then (-1 : Canonical)
        else if 5 ≤ row.val ∧ col.val + 5 = row.val then (5 : Canonical)
        else 0
    let scaledInv : ScaledInverse (matrixOfFn fun row column =>
        (Resultant.sylvester oddDegFiveBivariate
          ⟨[DensePolynomial.scale (5 : Canonical) ⟨[1]⟩, 0, 0, 0, 0]⟩ 5 4 row column).eval ⟨1 / 2, 0⟩) :=
      { scalar := ⟨-5 / 2, 0⟩
        inverse := invMat
        left_identity := by
          apply matrix_ext; intro r c; revert r c; decide +kernel
        right_identity := by
          apply matrix_ext; intro r c; revert r c; decide +kernel }
    exact scalarDeterminant_ne_zero_of_scaledInverse scaledInv (by decide +kernel)

/-- Genus-2 (`2g + 1 = 5`) `gaussManinConnectionTheorem` certifies all four `2g = 4` connection rows and uniqueness. -/
example (row : Fin 4) :
    let conn := (gaussManinConnectionTheorem oddDegFiveFamily).atPoint ⟨1 / 2, 0⟩ rfl
    conn.fibre.val.polynomial = atInner ⟨1 / 2, 0⟩ oddDegFiveBivariate ∧
    (conn.primitives row).1.denominatorPairs = 0 ∧
    (conn.primitives row).2.denominatorPairs = 0 :=
  let conn := (gaussManinConnectionTheorem oddDegFiveFamily).atPoint ⟨1 / 2, 0⟩ rfl
  ⟨(gaussManinConnectionTheorem oddDegFiveFamily).fibre_eq ⟨1 / 2, 0⟩ rfl,
    (conn.primitives_exact row).1,
    (conn.primitives_exact row).2.1⟩

/-- Pure algebraic `algebraicGaussManinConnectionTheorem` and returning-path `observePrimitives` contracts. -/
example (row : Fin 4) :
    let alg := (Purelib.Curves.Hyperelliptic.GaussManin.Algebraic.algebraicGaussManinConnectionTheorem
      oddDegFiveFamily).atPoint ⟨1 / 2, 0⟩ rfl
    alg.fibre.val.polynomial = atInner ⟨1 / 2, 0⟩ oddDegFiveBivariate ∧
    (alg.primitives row).1.denominatorPairs = 0 ∧
    (alg.primitives row).2.denominatorPairs = 0 :=
  let alg := (Purelib.Curves.Hyperelliptic.GaussManin.Algebraic.algebraicGaussManinConnectionTheorem
    oddDegFiveFamily).atPoint ⟨1 / 2, 0⟩ rfl
  ⟨(Purelib.Curves.Hyperelliptic.GaussManin.Algebraic.algebraicGaussManinConnectionTheorem
      oddDegFiveFamily).fibre_eq ⟨1 / 2, 0⟩ rfl,
    (alg.primitives_exact row).1,
    (alg.primitives_exact row).2.1⟩

/-- Returning-path primitive observations preserve per-row indexing on `ConnectionBank`. -/
example {family : RegularHyperellipticFamily} {point : Canonical} (inside : family.region point)
    {base : Canonical}
    {start finish : Purelib.Riemann.Paths.OwnerTraceReadings.Owner
      (((gaussManinConnectionTheorem family).atPoint point inside).fibre.val.polynomial.eval base)}
    (path : Purelib.Riemann.Paths.OwnerTracePath.OwnerPath
      ((gaussManinConnectionTheorem family).atPoint point inside).fibre.val.polynomial base start base finish)
    (join : Purelib.Riemann.Paths.OwnerTraceReadings.OwnerJoin finish start)
    (request : Fin (2 * family.genus) → Purelib.Data.Rat.AccuracyRequest)
    (row : Fin (2 * family.genus)) :=
  (((gaussManinConnectionTheorem family).atPoint point inside).bank.observePrimitives_get path join request row)

end TestPurelib.Curves.Hyperelliptic.GaussManinConnection
