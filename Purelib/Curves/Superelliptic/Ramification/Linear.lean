module

import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Curves.Superelliptic.Basic

public import Purelib.Curves.Superelliptic.Ramification
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Division

/-!
# Ramification powers of degree-one superelliptic equations

The original polynomial degree identifies its common ramification divisor
and the two divided coordinate powers without another curve realization.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve

open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- A degree-one polynomial has one original infinity ramification component. -/
theorem ramificationDivisor_eq_one_of_degree_one {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape)
    (degree : curve.polynomial.natDegree = 1) : curve.ramificationDivisor = 1 := by
  have divisor := curve.ramificationDivisor_dvd_degree
  rw [degree] at divisor
  exact Nat.Divisibility.eq_one_of_dvd_one divisor

/-- The actual infinity base power of a degree-one curve is its original sheet count. -/
theorem infinityBasePower_eq_of_degree_one {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape)
    (degree : curve.polynomial.natDegree = 1) : curve.infinityBasePower = sheets := by
  change sheets / curve.ramificationDivisor = sheets
  rw [curve.ramificationDivisor_eq_one_of_degree_one degree]
  exact Nat.Division.div_one sheets

/-- The actual infinity root power of a degree-one curve is one. -/
theorem infinityRootPower_eq_of_degree_one {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape)
    (degree : curve.polynomial.natDegree = 1) : curve.infinityRootPower = 1 := by
  change curve.polynomial.natDegree / curve.ramificationDivisor = 1
  rw [degree, curve.ramificationDivisor_eq_one_of_degree_one degree]

end Purelib.Curves.Superelliptic.Curve
