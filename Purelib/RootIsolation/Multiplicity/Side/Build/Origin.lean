module

public import Purelib.RootIsolation.Multiplicity.Side.Build

/-!
# Original positive-side family provenance

If the original side builder returns a positive side, its actual dependent
family is the family built from that very same retained positive input.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.Side.Build

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.Data.Rat.Fraction (Rational)

/-- A positive result of the original side constructor retains its actual built observation family. -/
theorem positive_family
    (source opposite : CoefficientPolynomial) (sourceNormalized : source.normalize = source)
    (sourceNonzero : source.isZero = false) (oppositeNonzero : opposite.isZero = false)
    (coprime : Dense.Gaussian.Coprime.Basic.CoprimeCertificate source opposite)
    (request : Option Rational) (input : PositiveSideInput source opposite)
    (family : PositiveSideInput.PositiveFamily input)
    (same : buildSide source opposite sourceNormalized sourceNonzero oppositeNonzero coprime request =
      .positive input family) : family = input.buildFamily request := by
  cases preprocessing : Dense.Gaussian.Squarefree.Decomposition.Compute.preprocess source with
  | zero certificate =>
      exact Bool.noConfusion (sourceNonzero.symm.trans certificate)
  | constant _ degreeZero =>
      have built := buildSide_eq_constant source opposite sourceNormalized sourceNonzero oppositeNonzero
        coprime degreeZero preprocessing request
      have impossible := built.symm.trans same
      cases impossible
  | positive retained =>
      let actual : PositiveSideInput source opposite :=
        { sourceNormalized := sourceNormalized
          preprocessing := retained
          oppositeNonzero := oppositeNonzero
          sourceOppositeCoprime := coprime }
      have built := buildSide_eq_positive source opposite sourceNormalized sourceNonzero oppositeNonzero
        coprime actual preprocessing rfl request
      have equal := built.symm.trans same
      have fields := Side.Basic.SideResult.positive.inj equal
      have inputEq : input = actual := fields.1.symm
      subst input
      exact (eq_of_heq fields.2).symm

end Purelib.RootIsolation.Multiplicity.Side.Build

end
