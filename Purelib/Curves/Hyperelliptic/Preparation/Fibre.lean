module

public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.Polynomial.Dense.Bivariate.Resultant.Squarefree
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Bivariate.Specialization
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # The original regular hyperelliptic fibre of a coefficient table

The leading coefficient preserves the original outer degree after
specialization. The derivative resultant supplies squarefreeness for
that same polynomial, in either finite degree parity.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Basic.HyperellipticCurve

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense
open Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Construct the fixed-genus curve over the actual original parameter specialization.

The finite coefficient table fixes the displayed odd or even degree.
The original leading coefficient and derivative resultant are tested at
the same parameter. The output curve uses the very polynomial retained
by the squarefree specialization.
-/
def ofRegularSpecialization {genus : Nat} (family : Bivariate.Basic.DenseBivariate Canonical)
    (degreeShape : family.coeffs.length - 1 = 2 * genus + 1 ∨ family.coeffs.length - 1 = 2 * genus + 2)
    (parameter : Canonical) (leadingNonzero : (family.coeffs.headD 0).eval parameter ≠ 0)
    (resultantNonzero :
      (Bivariate.Resultant.derivativeResultant family (family.coeffs.length - 1)).eval parameter ≠ 0) :
    {curve : HyperellipticCurve genus // curve.polynomial = Bivariate.Specialization.atInner parameter family} := by
  let degree := family.coeffs.length - 1
  have leading : Leading.LeadingTerm (Bivariate.Specialization.atInner parameter family) degree
      ((family.coeffs.headD 0).eval parameter) :=
    Bivariate.Specialization.atInner_leading_of_head_ne_zero family parameter leadingNonzero
  have degreePositive : 0 < degree := by
    cases degreeShape with
    | inl odd => change 0 < family.coeffs.length - 1; rewrite [odd]; exact Nat.zero_lt_succ _
    | inr even => change 0 < family.coeffs.length - 1; rewrite [even]; exact Nat.zero_lt_succ _
  have tableBound : family.coeffs.length ≤ degree + 1 := by unfold degree; omega0
  let admitted := Bivariate.Resultant.squarefreeAt family degree degreePositive tableBound parameter
    leading.nonzero resultantNonzero
  let polynomial := admitted.1.val
  have degreeReadback : polynomial.natDegree = degree :=
    (congrArg (fun value : CoefficientPolynomial => value.natDegree) admitted.1.property).trans leading.degree_eq
  let parity : HyperellipticDegreeShape polynomial genus :=
    if odd : degree = 2 * genus + 1 then .odd (degreeReadback.trans odd)
    else .even (degreeReadback.trans (degreeShape.resolve_left odd))
  exact ⟨⟨polynomial, Gaussian.Squarefree.Basic.polynomial_nonzero admitted.2, admitted.2, parity⟩,
    admitted.1.property⟩

end Purelib.Curves.Hyperelliptic.Basic.HyperellipticCurve

end
