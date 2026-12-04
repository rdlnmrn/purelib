module

public import Purelib.RootIsolation.Multiplicity.Side.CCL.Basic

/-! # Transport the canonical attachment of an original multiplicity side -/

public section

namespace Purelib.RootIsolation.Multiplicity.Side.CCL.Basic

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Multiplicity.Side.Basic (SideResult)

/-- Equal sides transport their canonical CCL attachment without replacing its observation family. -/
theorem sideCCL_transport {source opposite : CoefficientPolynomial}
    (left right : SideResult source opposite) (same : left = right) :
    (same ▸ sideCCL left) = sideCCL right := by
  cases same
  rfl

end Purelib.RootIsolation.Multiplicity.Side.CCL.Basic

end
