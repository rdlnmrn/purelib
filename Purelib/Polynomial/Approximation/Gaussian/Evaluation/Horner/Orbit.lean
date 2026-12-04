module

public import Purelib.Data.Function.Orbit
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

/-!
# Cached coherent polynomial orbit

The generic retained function orbit is specialized to the actual coherent
Horner operation and the original polynomial and input channel.
-/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

open Purelib.Data
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- A bounded orbit retaining each actual Horner channel and its previous-input equation. -/
abbrev Orbit (polynomial : CoefficientPolynomial) (start : CoherentNamed) (count : Nat) :=
  Data.Function.Orbit (polynomialEval polynomial) start count

/-- Compute and retain the finite chain of actual coherent Horner evaluations. -/
def orbit (polynomial : CoefficientPolynomial) (start : CoherentNamed) (count : Nat) :
    Orbit polynomial start count := Data.Function.Orbit.build (polynomialEval polynomial) count start

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner

end
