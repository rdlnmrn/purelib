module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Build
public import Purelib.RootIsolation.Multiplicity.Side.Build.Origin

/-!
# Original polynomial bank construction provenance

The nonzero polynomial bank retains the actual numerator side produced by
the original reduction and the canonical CCL attachment at that same side.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Build

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RootIsolation
open Purelib.RationalFunctions
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)

/-- A nonzero isolated result retains the exact original constructed numerator side. -/
theorem isolate_numeratorSide {polynomial : CoefficientPolynomial} (request : Option Rational)
    (result : NonzeroResult polynomial) (same : isolate polynomial request = .nonzero result) :
    result.rfap.numeratorSites = ArgumentPrinciple.General.numeratorSide result.rfap.input request := by
  unfold isolate ArgumentPrinciple.CCL.Build.prove ArgumentPrinciple.General.prove
    ArgumentPrinciple.General.withInput at same
  split at same
  · cases same
  · cases same
    rfl

/-- A nonzero isolated result retains the original complete CCL attachment on its actual numerator side. -/
theorem isolate_numeratorCCL {polynomial : CoefficientPolynomial} (request : Option Rational)
    (result : NonzeroResult polynomial) (same : isolate polynomial request = .nonzero result) :
    result.numeratorCCL = Multiplicity.Side.CCL.Basic.sideCCL result.rfap.numeratorSites := by
  have origin := isolate_newtonOrigins polynomial request
  rewrite [same] at origin
  exact origin.2.1

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Build

end
