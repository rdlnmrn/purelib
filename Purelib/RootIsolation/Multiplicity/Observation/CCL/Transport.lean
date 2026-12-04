module

public import Purelib.RootIsolation.Multiplicity.Observation.CCL.Basic

/-! # Transport the canonical attachment of an original factor observation -/

public section

namespace Purelib.RootIsolation.Multiplicity.Observation.CCL.Basic

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)

/-- Equal observations transport their canonical CCL attachment without replacing its retained boxes. -/
theorem observationCCL_transport {source opposite : CoefficientPolynomial}
    {input : PositiveSideInput source opposite} {context : Context.Basic.PositiveContext input.entries}
    (left right : PositiveSideInput.FactorObservation input context) (same : left = right) :
    (same ▸ observationCCL left) = observationCCL right := by
  cases same
  rfl

end Purelib.RootIsolation.Multiplicity.Observation.CCL.Basic

end
