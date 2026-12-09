module

import Purelib.Polynomial.Dense.Gaussian.Basic

public import Purelib.Curves.Superelliptic.Basic
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Monodromy

/-!
# Power-circuit sheet permutations for superelliptic inputs

The original sheet count selects the certified unit power circuit and its
single-cycle root-owner permutation. This supplies the cyclic sheet labels
used by the finite attaching model. Identifying this circuit with an actual
curve branch chart requires a separate chart-transport certificate.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Data.Fin
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- The certified unit power-circuit permutation at the curve's original sheet count. -/
@[expose] def Curve.powerMonodromy {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] : Bijection sheets sheets :=
  Monodromy.permutation curve.rootDegree curve.sheetsAtLeastTwo

/-- The original power-circuit permutation cycles through all the curve's sheet labels. -/
theorem Curve.powerMonodromy_isSingleCycle {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    Bijection.IsSingleCycle curve.powerMonodromy :=
  Monodromy.permutation_isSingleCycle curve.rootDegree curve.sheetsAtLeastTwo

end Purelib.Curves.Superelliptic
