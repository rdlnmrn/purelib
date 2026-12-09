module

public import Purelib.Curves.Superelliptic.Infinity.FibreMatching
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Residual.Global.Stability
import Purelib.Approximation.Gaussian.Geometric.Equivalence

/-!
# Agreement of the original matching labels

The original matching identifies two labels when their saved images
compare to equivalent physical names.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.EndpointTables

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation.Residual.Global.Assignment.Preparation (RootSelection)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open OuterRadius

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {extra : Option (List Fraction.Rational)}
  {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ Gaussian.Norm.Basic.normSq point}

/-- Equivalent retained physical names determine one reciprocal matching label.

Both comparisons retain the actual selected image, and the same comparison
of the retained ordinary selections identifies the two labels.
-/
public theorem reciprocalLabels_eq {one : curve.infinityBasePower = 1}
    {inputs : payment.ReciprocalInputs point outside one}
    (matched : ReciprocalInputs.FibreMatchingAt inputs)
    (firstLabel lastLabel : Fin prepared.components.components.length) {firstName lastName : Named}
    (firstImage : NamedEquivalent (matched.matching.get firstLabel).image.val.2.name firstName)
    (physical : NamedEquivalent firstName lastName)
    (lastImage : NamedEquivalent (matched.matching.get lastLabel).image.val.2.name lastName) :
    firstLabel = lastLabel := by
  let firstEntry := matched.matching.get firstLabel
  let lastEntry := matched.matching.get lastLabel
  let programs : NamedEquivalent firstEntry.samples.val.toApproximation.toNamed
      lastEntry.samples.val.toApproximation.toNamed :=
    firstEntry.valueEquivalent.symm.trans
      (firstImage.trans (physical.trans (lastImage.symm.trans lastEntry.valueEquivalent)))
  have originalOwners := RootSelection.owner_eq_of_equivalent firstEntry.selection lastEntry.selection
    (GeometricApproximation.equivalent_of_named firstEntry.samples.val lastEntry.samples.val programs)
  have sameOwner : firstEntry.owner = lastEntry.owner :=
    Fin.ext (congrArg (fun owner => owner.val) originalOwners)
  exact matched.matching.bijection.forward_injective
    ((matched.matching.forward firstLabel).trans (sameOwner.trans (matched.matching.forward lastLabel).symm))

/-- Equivalent retained physical names determine one higher-power matching label.

Both comparisons retain the actual selected image, and the same comparison
of the retained ordinary selections identifies the two labels.
-/
public theorem higherLabels_eq {requested : Nat}
    {roots : payment.ParameterRoots point outside requested} {inputs : roots.Inputs}
    (matched : ParameterRoots.FibreMatchingAt roots inputs)
    (firstLabel lastLabel : Fin sheets) {firstName lastName : Named}
    (firstImage : NamedEquivalent (matched.matching.get firstLabel).image.val.2.name firstName)
    (physical : NamedEquivalent firstName lastName)
    (lastImage : NamedEquivalent (matched.matching.get lastLabel).image.val.2.name lastName) :
    firstLabel = lastLabel := by
  let firstEntry := matched.matching.get firstLabel
  let lastEntry := matched.matching.get lastLabel
  let programs : NamedEquivalent firstEntry.samples.val.toApproximation.toNamed
      lastEntry.samples.val.toApproximation.toNamed :=
    firstEntry.valueEquivalent.symm.trans
      (firstImage.trans (physical.trans (lastImage.symm.trans lastEntry.valueEquivalent)))
  have originalOwners := RootSelection.owner_eq_of_equivalent firstEntry.selection lastEntry.selection
    (GeometricApproximation.equivalent_of_named firstEntry.samples.val lastEntry.samples.val programs)
  have sameOwner : firstEntry.owner = lastEntry.owner :=
    Fin.ext (congrArg (fun owner => owner.val) originalOwners)
  exact matched.matching.bijection.forward_injective
    ((matched.matching.forward firstLabel).trans (sameOwner.trans (matched.matching.forward lastLabel).symm))

end BoundaryGrid.EndpointTables
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
