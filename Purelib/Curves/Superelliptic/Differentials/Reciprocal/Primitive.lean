module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal
public import Purelib.Approximation.InverseRootPolynomial

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-!
# Original finite mixed primitives from retained reciprocal-power Models

The actual Model and inverse-degree value determine one finite refinement.
Every original saved row remains in the full reciprocal polynomial; its
actual polynomial value is passed once to the original DensePrimitive
constructor. A numerical clearance floor pays the original common radius.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- The original positive root floor, reciprocal radius and full saved-row error multiplier at an actual box. -/
@[expose] def PrimitivePayment (rows : curve.RowPolynomials coefficients) (box : Box)
    (floor : Fraction.Rational) : Type :=
  (lower : {b : Fraction.Rational // b = min 1 (floor / 4) ∧ 0 < b}) ×
  (radius : {r : Fraction.Rational // r = max (1 + 4 / floor) (1 / lower.val) ∧ 0 ≤ r}) ×
    {bound : Fraction.Rational // bound = rows.reciprocalVariationBound box radius.val ∧ 0 ≤ bound}

/-- Cache the unchanged common reciprocal radius and complete-row multiplier from an actual positive floor. -/
def preparePrimitivePayment (rows : curve.RowPolynomials coefficients) (box : Box)
    (floor : Fraction.Rational) (positive : 0 < floor) : rows.PrimitivePayment box floor :=
  by exact PowerSum.preparePrimitivePayment rows.val box floor positive

/-- The original three-field mixed primitive at one actual Model refinement.

The retained refinement, full saved-row polynomial and original
DensePrimitive have their same original identities and dependent parents.
This is an exact product view, with no new nominal model or primitive.
-/
@[expose] def MixedPrimitive (rows : curve.RowPolynomials coefficients) {box : Box}
    (model : InverseRootPolynomial.Model curve.polynomial box degree) (inverse : Canonical)
    (inverse_eq : inverse = InverseRootPolynomial.Power.inverse degree) (index : Nat) : Type :=
  (refined : {m : InverseRootPolynomial.Model curve.polynomial box degree //
    m = model.refinePower inverse inverse_eq index}) ×
  (polynomial : {p : CoefficientPolynomial // p = rows.reciprocalPolynomial refined.val.value}) ×
    Primitive.Certificate.DensePrimitive polynomial.val box

/-- Refine the actual supplied Model once and retain its one full-row polynomial and original dense primitive. -/
@[expose] def prepareMixedPrimitive (rows : curve.RowPolynomials coefficients) {box : Box}
    (model : InverseRootPolynomial.Model curve.polynomial box degree) (inverse : Canonical)
    (inverse_eq : inverse = InverseRootPolynomial.Power.inverse degree) (index : Nat) :
    rows.MixedPrimitive model inverse inverse_eq index :=
  let retained := PowerSum.prepareMixedPrimitive curve.polynomial rfl rows.val model inverse inverse_eq index
  ⟨retained.1,
    ⟨retained.2.1.val, retained.2.1.property.trans
      (rows.reciprocalPolynomial_values retained.1.val.value).symm⟩,
    retained.2.2⟩

namespace MixedPrimitive

variable {rows : curve.RowPolynomials coefficients} {box : Box}
  {original : InverseRootPolynomial.Model curve.polynomial box degree} {inverse : Canonical}
  {inverse_eq : inverse = InverseRootPolynomial.Power.inverse degree} {index : Nat}

/-- Read the actual same retained finite Model refinement. -/
@[expose] def model (mixed : rows.MixedPrimitive original inverse inverse_eq index) :
    InverseRootPolynomial.Model curve.polynomial box degree := mixed.1.val

/-- Read the retained complete saved-row reciprocal polynomial. -/
@[expose] def polynomial (mixed : rows.MixedPrimitive original inverse inverse_eq index) : CoefficientPolynomial :=
  mixed.2.1.val

/-- Read the original DensePrimitive of that same retained full polynomial. -/
@[expose] def primitive (mixed : rows.MixedPrimitive original inverse inverse_eq index) :
    Primitive.Certificate.DensePrimitive mixed.polynomial box := mixed.2.2

/-- The saved polynomial retains every original row at its same finite Model value. -/
theorem polynomial_eq (mixed : rows.MixedPrimitive original inverse inverse_eq index) :
    mixed.polynomial = rows.reciprocalPolynomial mixed.model.value := mixed.2.1.property

end MixedPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
