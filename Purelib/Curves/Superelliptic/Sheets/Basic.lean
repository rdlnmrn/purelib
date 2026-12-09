module

public import Purelib.Curves.Superelliptic.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.Power
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Operationally certified sheet values on power curves

The original curve and exact base point index each sheet value. Its named
coordinate retains whole-ball apartness and an operational power equation
with evaluation of that same defining polynomial.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence

set_option genInjectivity false in
/-- One apart coherent sheet coordinate satisfying its original curve equation.

The power comparison uses the retained named coordinate. The curve, exact
base point and bounded sheet label remain the original owners and indices. -/
structure SheetValue {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (point : Gaussian.Basic.Canonical) where
  /-- The original coherent named sheet coordinate. -/ value : CoherentNamed
  /-- Whole-ball apartness of that same coordinate for certified division. -/ apart : Named.Apart value.name
  /-- The finite sheet label retained above the exact base point. -/ sheet : Fin sheets
  /-- The original coordinate's power agrees operationally with the defining polynomial at that point. -/
  curveEquation : NamedEquivalent (Power.positivePower value (sheets - 1)).name
    (Horner.polynomialEval curve.polynomial (Coherence.exact point)).name

constructive_injectivity SheetValue

end Purelib.Curves.Superelliptic
