module

public import Purelib.Polynomial.Dense.Gaussian.Basic

public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
public import Purelib.Data.Nat.Coprime.Basic
public import Purelib.Data.Nat.Positive
import Purelib.Data.Nat.Divisibility
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Executable superelliptic curve inputs

The equation `y^m = f(x)` retains its original Gaussian-rational polynomial,
squarefreeness certificate and positive degree. Coprime inputs extend this
same owner with executable Bézout coefficients for the sheet count and degree.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Data.Nat
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

set_option genInjectivity false in
/-- Positive degree and a nontrivial sheet count for a superelliptic polynomial.

This is the unrestricted degree shape. More specific shapes can instead retain
their original genus equations in the same curve structure. -/
structure DegreeCertificate (sheets : Nat)
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial) : Type where
  /-- The defining polynomial has positive degree. -/
  degreePositive : 0 < polynomial.natDegree
  /-- There are at least two sheets. -/
  sheetsAtLeastTwo : 2 ≤ sheets

constructive_injectivity DegreeCertificate

set_option genInjectivity false in
/-- A positive-degree squarefree polynomial defining a displayed superelliptic equation.

The natural parameter is the sheet count in `y^sheets = polynomial(x)`.
The original polynomial and its validity certificates remain part of the owner.
The degree-shape parameter permits the existing hyperelliptic genus equations
and unrestricted positive-degree inputs to use this same structure. -/
structure Curve (sheets : Nat)
    (DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type := DegreeCertificate sheets) where
  /-- The original Gaussian-rational polynomial in the displayed equation. -/
  polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial
  /-- The defining polynomial is not zero. -/
  nonzero : polynomial.isZero = false
  /-- The defining polynomial has no repeated factor. -/
  squarefree : Squarefree.Basic.SquarefreeCertificate polynomial
  /-- The retained degree conditions for this original polynomial. -/
  degreeShape : DegreeShape polynomial

constructive_injectivity Curve

namespace Curve

set_option genInjectivity false in
/-- Positive degree and nontrivial sheet count for the same retained degree shape.

Both fields concern the original curve and are propositions. No polynomial,
root, numerical bound or degree-shape value is constructed by this capability.
-/
class Bounds {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) : Prop where
  /-- The original defining polynomial has positive degree. -/
  degreePositive : 0 < curve.polynomial.natDegree
  /-- The original sheet count is at least two. -/
  sheetsAtLeastTwo : 2 ≤ sheets

/-- The original unrestricted degree certificate supplies its two retained bounds.

The same curve's existing proof fields discharge both propositions. The
instance retains no numerical data and constructs no replacement curve.
-/
instance defaultBounds {sheets : Nat} (curve : Curve sheets) : Bounds curve where
  degreePositive := curve.degreeShape.degreePositive
  sheetsAtLeastTwo := curve.degreeShape.sheetsAtLeastTwo

end Curve

set_option genInjectivity false in
/-- A superelliptic curve with retained coprimality of its sheet count and degree.

The parent is the original curve owner. The additional certificate stores the
integer coefficients of a unit Bézout identity for that parent's degree. -/
structure CoprimeCurve (sheets : Nat) extends Curve sheets where
  /-- The sheet count and the original polynomial degree have a unit Bézout identity. -/
  coprime : Coprime.Basic.CoprimeCertificate sheets polynomial.natDegree

constructive_injectivity CoprimeCurve

/-- The positive degree retained by the original curve bounds. -/
theorem Curve.degreePositive {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : 0 < curve.polynomial.natDegree :=
  (inferInstance : Curve.Bounds curve).degreePositive

/-- The nontrivial sheet count retained by the original curve bounds. -/
theorem Curve.sheetsAtLeastTwo {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : 2 ≤ sheets :=
  (inferInstance : Curve.Bounds curve).sheetsAtLeastTwo

/-- The positive power degree belonging to the curve's retained sheet count. -/
@[expose] def Curve.rootDegree {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : Positive.RootDegree :=
  ⟨sheets, by have bound := curve.sheetsAtLeastTwo; omega0⟩

/-- Any coprime superelliptic curve has polynomial degree with nonzero remainder modulo its sheet count.

A zero remainder would make `sheets` a common divisor of the retained Bézout
inputs, contradicting `2 ≤ sheets`. -/
theorem CoprimeCurve.degree_mod_bounds {sheets : Nat} (curve : CoprimeCurve sheets) :
    0 < curve.polynomial.natDegree % sheets ∧ curve.polynomial.natDegree % sheets < sheets := by
  have hGe : 2 ≤ sheets := curve.toCurve.sheetsAtLeastTwo
  have hNe : curve.polynomial.natDegree % sheets ≠ 0 := by
    intro remainderZero
    have commonDivisor := curve.coprime.eq_one_of_dvd (Divisibility.refl sheets)
      (Divisibility.of_mod_eq_zero remainderZero)
    omega0
  have hLt : curve.polynomial.natDegree % sheets < sheets := Nat.mod_lt _ (by omega0)
  exact ⟨by omega0, hLt⟩

/-- A three-sheet coprime curve has degree congruent to one or two modulo three.

Specialization of `CoprimeCurve.degree_mod_bounds` to three sheets. -/
theorem CoprimeCurve.degree_residue (curve : CoprimeCurve 3) :
    curve.polynomial.natDegree % 3 = 1 ∨ curve.polynomial.natDegree % 3 = 2 := by
  have bounds := curve.degree_mod_bounds
  omega0

end Purelib.Curves.Superelliptic
