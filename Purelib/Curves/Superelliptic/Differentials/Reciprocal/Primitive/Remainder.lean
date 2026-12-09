module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Coefficients.Envelope.Antiderivative
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse

-- The bound follows the original complete mixed polynomial's private fold definition.
import Purelib.Polynomial.Dense.Gaussian.PowerSum

/-! # Coefficient-independent Horner ceilings for the original mixed affine primitive -/

namespace Purelib.Curves.Superelliptic.Curve

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Bounds.Coefficients (Envelope of_members)
open Dense.Gaussian.Antiderivative (denseAntiderivative)
open Dense.Gaussian.Bounds.Box.Taylor (denseTaylorRemainderBound)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- The normalized coefficient envelope of one original denominator row. -/
@[expose] public def normalizedRowEnvelope (curve : Curve sheets DegreeShape)
    (row : Fin (sheets - 1)) : Envelope :=
  ⟨curve.differentialCount (row.val + 1), 2⟩

/-- Every coefficient of the original retained denominator row satisfies the normalized envelope. -/
public theorem RowPolynomials.normalizedRowEnvelope_fits (rows : curve.RowPolynomials coefficients)
    (bounded : ∀ index, normSq (coefficients index) ≤ 2) (row : Fin (sheets - 1)) :
    (curve.normalizedRowEnvelope row).Fits (rows.val row) := by
  let source := fun index => coefficients (Differential.ofFamily curve row index).index
  have literal : (rows.val row).coeffs = (List.ofFn source).reverse :=
    (congrArg (fun polynomial : CoefficientPolynomial => polynomial.coeffs) (rows.row_eq row)).trans
      (curve.rowPolynomial_coeffs coefficients row)
  refine ⟨?_, (by decide : (0 : Rational) ≤ 2), ?_⟩
  · rw [literal, Reverse.length_reverse, OfFn.Basic.length_ofFn]
    exact Nat.le_refl _
  · rw [literal]
    apply of_members
    intro entry member
    obtain ⟨index, read⟩ := OfFn.Basic.mem_ofFn.mp ((Reverse.mem_reverse _).mp member)
    cases read
    exact bounded (Differential.ofFamily curve row index).index

/-- The envelope for the same complete reciprocal-power sum at a fixed Model polynomial. -/
@[expose] public def reciprocalEnvelope (curve : Curve sheets DegreeShape) (inverse : CoefficientPolynomial) :
    Envelope :=
  let inverseEnvelope := Envelope.ofPolynomial inverse
  let terms := List.ofFn fun row : Fin (sheets - 1) =>
    (curve.normalizedRowEnvelope row).mul (inverseEnvelope.power (row.val + 1))
  terms.foldl Envelope.add ⟨0, 0⟩

/-- The bound retains the same full stored coefficient polynomial and every original reciprocal power. -/
public theorem RowPolynomials.reciprocalEnvelope_fits (rows : curve.RowPolynomials coefficients)
    (bounded : ∀ index, normSq (coefficients index) ≤ 2) (inverse : CoefficientPolynomial) :
    (curve.reciprocalEnvelope inverse).Fits (rows.reciprocalPolynomial inverse) := by
  let inverseEnvelope := Envelope.ofPolynomial inverse
  let entry (row : Fin (sheets - 1)) :=
    (rows.val row * Dense.Power.power inverse (row.val + 1),
      (curve.normalizedRowEnvelope row).mul (inverseEnvelope.power (row.val + 1)))
  have kept (row : Fin (sheets - 1)) : (entry row).2.Fits (entry row).1 :=
    (rows.normalizedRowEnvelope_fits bounded row).mul
      ((Envelope.ofPolynomial_fits inverse).power (row.val + 1))
  have empty : (⟨0, 0⟩ : Envelope).Fits (0 : CoefficientPolynomial) :=
    ⟨Nat.le_refl _, (by decide : (0 : Rational) ≤ 0), True.intro⟩
  have together := Envelope.fits_foldl_add (List.ofFn entry) (fun pair member => by
    obtain ⟨row, read⟩ := OfFn.Basic.mem_ofFn.mp member
    cases read
    exact kept row) empty
  rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at together
  rw [rows.reciprocalPolynomial_values]
  exact together

/-- One coefficient-independent remainder ceiling for the exact antiderivative at the fixed Model and box. -/
@[expose] public def reciprocalPrimitiveRemainderBound (curve : Curve sheets DegreeShape)
    (inverse : CoefficientPolynomial) (box : Box) : Rational :=
  (curve.reciprocalEnvelope inverse).antiderivative.remainderBound box

/-- The actual dense antiderivative's Horner remainder is bounded for every normalized finite coefficient vector. -/
public theorem RowPolynomials.reciprocalPrimitiveRemainderBound_le (rows : curve.RowPolynomials coefficients)
    (bounded : ∀ index, normSq (coefficients index) ≤ 2) (inverse : CoefficientPolynomial) (box : Box) :
    denseTaylorRemainderBound (denseAntiderivative (rows.reciprocalPolynomial inverse)) box ≤
      curve.reciprocalPrimitiveRemainderBound inverse box :=
  (rows.reciprocalEnvelope_fits bounded inverse).antiderivative.remainderBound_le box

end Purelib.Curves.Superelliptic.Curve
