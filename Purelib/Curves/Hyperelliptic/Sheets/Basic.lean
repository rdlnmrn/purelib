module

public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Curves.Superelliptic.Sheets.Basic
public import Purelib.Approximation.Gaussian.Provenance.Power
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

/-!
# Certified sheet values on the original double-cover curve

The original double-cover degree certificate and curve remain the parents
of the shared power-curve sheet certificate. Its power equation reduces to
exactly the original self-product equation.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Sheets.Basic

open Purelib.Curves
open Purelib.Data
open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- An apart coherent sheet coordinate on the original double-cover curve.

The shared certificate retains the same curve, base point, sheet label,
name and apartness certificate. Its square comparison is the original
self-product comparison with the defining polynomial evaluation. -/
abbrev AlgebraicSheetValue {genus : Nat} (curve : Hyperelliptic.Basic.HyperellipticCurve genus)
    (point : Gaussian.Basic.Canonical) := Superelliptic.SheetValue curve point

namespace AlgebraicSheetValue

/-- Read the original sheet equation at its retained exact base coordinate. -/
def squareIdentity {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus}
    {point : Data.Gaussian.Basic.Canonical} (sheet : AlgebraicSheetValue curve point) :
    Provenance.Power.PowerIdentity sheet.value 2 (curve.polynomial.eval point) :=
  Provenance.Power.PowerIdentity.ofSquare
    (Equivalence.NamedEquivalent.trans sheet.curveEquation
      (Horner.polynomialEval_exact curve.polynomial point))

end AlgebraicSheetValue

end Purelib.Curves.Hyperelliptic.Sheets.Basic
