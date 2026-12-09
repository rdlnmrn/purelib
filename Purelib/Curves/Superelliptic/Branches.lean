module

public import Purelib.Curves.Superelliptic.Basic
public import Purelib.RootIsolation.FTA.Positive.CCL.Build
public import Purelib.RootIsolation.Progressive.Power.Frame.Basic
import Purelib.RootIsolation.FTA.Positive.Input
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Data.Gaussian.Basic
import Purelib.RootIsolation.Progressive.Chamber.Frame

/-!
# Branch isolation and power fibres of superelliptic curves

Finite branch isolation retains the defining polynomial, including the exact
linear terminal. A nonzero fibre uses the existing arbitrary-degree power
constructor, so its complete owner family belongs to the original radicand
and curve sheet count.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Data
open Purelib.RootIsolation
open Purelib.Polynomial

/-- Construct the complete branch-root result for the original defining polynomial.

Degree one returns an exact terminal. Larger degrees retain the complete
family of independently refining root tracks of the same polynomial. -/
@[expose] def Curve.branchRoots {sheets : Nat}
    {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (degreePositive : 0 < curve.polynomial.natDegree) :
    FTA.Positive.CCL.Basic.PositiveResult curve.polynomial :=
  FTA.Positive.CCL.Build.provePositive
    { squarefree := curve.squarefree
      degreePositive := degreePositive }

/-- Construct the full sheet-owner frame above a displayed non-branch Gaussian point.

The parameter is exactly the defining polynomial evaluated at the supplied
point. The frame's power degree is the curve's retained sheet count. -/
@[expose] def Curve.fibreFrame {sheets : Nat}
    {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (point : Gaussian.Basic.Canonical) (valueNonzero : curve.polynomial.eval point ≠ 0) :
    Progressive.Chamber.Frame.ChamberFrame :=
  Progressive.Power.Frame.Basic.chamberFrame valueNonzero curve.rootDegree curve.sheetsAtLeastTwo

/-- The sheet-owner frame has exactly the original curve's sheet count. -/
theorem Curve.fibreFrame_degree {sheets : Nat}
    {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (point : Gaussian.Basic.Canonical) (valueNonzero : curve.polynomial.eval point ≠ 0) :
    (curve.fibreFrame point valueNonzero).degree = sheets :=
  Progressive.Power.Frame.Basic.chamberFrame_degree valueNonzero curve.rootDegree curve.sheetsAtLeastTwo

/-- The retained fibre owners belong to the displayed equation at the original point. -/
theorem Curve.fibreFrame_polynomial {sheets : Nat}
    {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (point : Gaussian.Basic.Canonical) (valueNonzero : curve.polynomial.eval point ≠ 0) :
    (curve.fibreFrame point valueNonzero).polynomial =
      Power.Gaussian.rootPolynomial (curve.polynomial.eval point) curve.rootDegree :=
  Progressive.Power.Frame.Basic.chamberFrame_polynomial valueNonzero curve.rootDegree curve.sheetsAtLeastTwo

end Purelib.Curves.Superelliptic
