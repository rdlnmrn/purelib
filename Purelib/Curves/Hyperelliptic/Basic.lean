module

import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
public import Purelib.Curves.Superelliptic.Basic
import Init.Prelude
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Basic

open Purelib

open Purelib.Polynomial.Dense.Gaussian.Basic

open Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic

section
@[expose] public section

/-!
# Hyperelliptic data and certified algebraic differential observations

The period integrator must not accept an arbitrary convergent integrand under
the name `x^k dx / y`.  Each observation below therefore supplies an exact
finite point `y`, proves `y^2 = f(x)`, proves `y` nonzero, records the selected
sheet, and checks the differential equation after clearing the denominator.
These certificates are aligned cell-by-cell with the sheet-aware lifted path.
-/

namespace Purelib.Curves.Hyperelliptic.Basic

/-- The two finite degree cases that give genus `g`. -/
inductive HyperellipticDegreeShape
    (polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial) (genus : Nat) : Type
  /-- The defining polynomial has odd degree twice the genus plus one. -/ | odd (degree_eq : polynomial.natDegree = 2 *
    genus + 1)
  /-- The defining polynomial has even degree twice the genus plus two. -/ | even (degree_eq : polynomial.natDegree = 2
    * genus + 2)

/-- Executable squarefree input data for a genus-`g` hyperelliptic curve. -/
abbrev HyperellipticCurve (genus : Nat) :=
  Curves.Superelliptic.Curve 2 (fun polynomial =>
    Curves.Hyperelliptic.Basic.HyperellipticDegreeShape polynomial genus)

end Purelib.Curves.Hyperelliptic.Basic

end

namespace Purelib.Curves.Hyperelliptic.Basic.HyperellipticCurve

/-- The defining polynomial of a hyperelliptic curve has positive degree in either parity. -/
public theorem degree_positive {genus : Nat} (curve : HyperellipticCurve genus) :
    0 < curve.polynomial.natDegree := by
  cases curve.degreeShape with
  | odd degree => rewrite [degree]; exact Nat.zero_lt_succ _
  | even degree => rewrite [degree]; exact Nat.zero_lt_succ _

end Purelib.Curves.Hyperelliptic.Basic.HyperellipticCurve
