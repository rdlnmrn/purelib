module

public import Purelib.Polynomial.Power.Gaussian.Squarefree
public import Purelib.Polynomial.Dense.Gaussian.Coefficient.Monic

/-! The original monic coefficient reference for a finite power polynomial. -/

public section

namespace Purelib.Polynomial.Power.Gaussian

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial.Dense.Gaussian.Coefficient (Monic)

/-- The monic reference contains the same original descending non-leading power coefficients. -/
@[expose] def reference (parameter : Canonical) (degree : RootDegree) : Monic :=
  ⟨(rootPolynomial parameter degree).coeffs.tail⟩

/-- The reference polynomial is the original power polynomial. -/
theorem reference_polynomial (parameter : Canonical) (degree : RootDegree) :
    (reference parameter degree).polynomial = rootPolynomial parameter degree := rfl

/-- The exact reference has the original displayed positive degree. -/
theorem reference_degree (parameter : Canonical) (degree : RootDegree) :
    (reference parameter degree).degree = degree.value :=
  ((reference parameter degree).polynomial_natDegree).symm.trans (rootPolynomial_degree parameter degree)

/-- A nonzero parameter retains its original squarefree certificate. -/
@[expose] def referenceSquarefree {parameter : Canonical} (nonzero : parameter ≠ 0) (degree : RootDegree) :
    Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate (reference parameter degree).polynomial :=
  Squarefree.squarefree nonzero degree

end Purelib.Polynomial.Power.Gaussian
