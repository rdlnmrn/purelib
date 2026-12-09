module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Connection
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Preparation.Fibre
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Bivariate.Basic
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! Regular parameter families of exact hyperelliptic fibres. -/

public section

namespace Purelib.Curves.Hyperelliptic.Family

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter (ConnectionBank)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Bivariate.Resultant (derivativeResultant)
open Purelib.Polynomial.Dense.Bivariate.Specialization (atInner)

set_option genInjectivity false in
/-- Intrinsic finite data for a regular one-parameter hyperelliptic family.

No root frames, clearances, subdivisions, braid words, period jets or
connection certificates are supplied by the caller; only the exact bivariate
coefficient table, fixed genus and degree parity, and exact regular parameter
region are given.
-/
structure RegularHyperellipticFamily where
  /-- The fixed genus of every regular fibre in the family. -/
  genus : Nat
  /-- Exact bivariate polynomial coefficients in `x` (outer) and parameter `t` (inner). -/
  coefficients : GaussianBivariate
  /-- Fixed odd (`2g + 1`) or even (`2g + 2`) outer degree shape. -/
  degreeShape :
    coefficients.coeffs.length - 1 = 2 * genus + 1 ∨
      coefficients.coeffs.length - 1 = 2 * genus + 2
  /-- The specified regular parameter region. -/
  region : Canonical → Prop
  /-- The leading coefficient in `x` does not vanish on the regular region. -/
  leading_nonzero :
    ∀ {parameter : Canonical}, region parameter →
      (coefficients.coeffs.headD 0).eval parameter ≠ 0
  /-- The derivative resultant does not vanish on the regular region. -/
  resultant_nonzero :
    ∀ {parameter : Canonical}, region parameter →
      (derivativeResultant coefficients (coefficients.coeffs.length - 1)).eval parameter ≠ 0

namespace RegularHyperellipticFamily

/-- The fixed outer degree of the family. -/
@[expose] def degree (family : RegularHyperellipticFamily) : Nat :=
  family.coefficients.coeffs.length - 1

/-- Every regular hyperelliptic family has positive outer degree. -/
theorem degree_positive (family : RegularHyperellipticFamily) : 0 < family.degree := by
  cases family.degreeShape with
  | inl odd => change 0 < family.coefficients.coeffs.length - 1; rw [odd]; exact Nat.zero_lt_succ _
  | inr even => change 0 < family.coefficients.coeffs.length - 1; rw [even]; exact Nat.zero_lt_succ _

/-- Every positive-genus regular hyperelliptic family has degree at least three. -/
theorem degree_ge_two_of_genus_pos (family : RegularHyperellipticFamily)
    (positive : 0 < family.genus) : 3 ≤ family.degree := by
  cases family.degreeShape with
  | inl odd => change 3 ≤ family.coefficients.coeffs.length - 1; omega0
  | inr even => change 3 ≤ family.coefficients.coeffs.length - 1; omega0

/-- Every even-degree regular hyperelliptic family has degree at least two. -/
theorem degree_ge_two_of_even (family : RegularHyperellipticFamily)
    (even : family.degree = 2 * family.genus + 2) : 2 ≤ family.degree := by
  omega0

/-- Construct the regular hyperelliptic curve at any parameter in the family's regular region. -/
def fibre (family : RegularHyperellipticFamily) (parameter : Canonical)
    (inside : family.region parameter) :
    {curve : HyperellipticCurve family.genus //
      curve.polynomial = atInner parameter family.coefficients} :=
  HyperellipticCurve.ofRegularSpecialization family.coefficients family.degreeShape parameter
    (family.leading_nonzero inside) (family.resultant_nonzero inside)

/-- Construct the full `2g × 2g` algebraic Gauss–Manin connection bank at any regular parameter. -/
def connectionBank (family : RegularHyperellipticFamily) (parameter : Canonical)
    (inside : family.region parameter) :=
  ConnectionBank.ofRegularSpecialization (genus := family.genus) family.coefficients
    family.degreeShape parameter (family.leading_nonzero inside) (family.resultant_nonzero inside)

end RegularHyperellipticFamily

end Purelib.Curves.Hyperelliptic.Family

end
