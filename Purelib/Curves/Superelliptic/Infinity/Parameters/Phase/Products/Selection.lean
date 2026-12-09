module

public import Purelib.Curves.Superelliptic.Infinity.Parameters.Phase.Products.Banks

import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products.Unit
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Products of the retained infinity phase

The same saved m-circuit supplies its factor to the ramification-divisor
power. The resulting unit factor acts by actual product selection in the
supplied parameter-root frame. Original products, selected indices and
both numerical inverse vectors remain retained; no cyclic index order or
directed perimeter action is assumed.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Unit.Chain.Basic
open Purelib.RootIsolation.Progressive.Power.Frame.Preparation (Prepared)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace ComponentCoordinates.ReciprocalPreparation.OuterRadius

section Parameters

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {extra : Option (List Fraction.Rational)}
  {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

namespace ParameterRoots

namespace PhaseProducts

variable {phase : ParameterPhase prepared} {roots : payment.ParameterRoots point outside requested}

/-- The supplied original output and the retained resampling agree from the same paid parameter. -/
private def paidOutput (roots : payment.ParameterRoots point outside requested)
    (index : Fin roots.degree.val.value) (source : GeometricApproximation)
    (same : source = (roots.outputs.get index).val) :
    NamedEquivalent source.toApproximation.toNamed (roots.parameter index).toApproximation.toNamed :=
  ((NamedEquivalent.refl source.toApproximation.toNamed).transport rfl
    (congrArg (fun value : GeometricApproximation => value.toApproximation.toNamed) same)).trans
      (roots.get index).1.equivalent

/-- The original saved product selection followed by the selected owner's actual resampling. -/
private def selectedPaidOutput (roots : payment.ParameterRoots point outside requested)
    (factor : GeometricApproximation) (products : Prepared.Products roots.frame roots.family factor)
    (index : Fin roots.degree.val.value)
    (entry : Prepared.ProductEntry roots.frame roots.family products.1.val factor index) :
    NamedEquivalent entry.product.val.toApproximation.toNamed
      (roots.parameter (Power.Localization.ownerIndex entry.selection)).toApproximation.toNamed :=
  (roots.frame.selected_output roots.family roots.outputs products.1.val products.1.property
    entry.product.val entry.selection).trans (roots.get (Power.Localization.ownerIndex entry.selection)).1.equivalent

/-- The selected parameter root agrees with multiplication of the same paid input by the saved circuit-phase power.

Both paid programs retain their original resampling comparisons. The
actual product selection is compared through the same saved frame outputs;
its factor comparison consumes the retained named power as a value.
-/
def parameter_equivalent (saved : PhaseProducts phase roots) (index : Fin roots.degree.val.value) :
    NamedEquivalent
      (CoherentNamed.ofApproximation (roots.parameter (saved.matching.forward index)).toApproximation).name
      (CoherentNamed.mul (CoherentNamed.ofApproximation (roots.parameter index).toApproximation)
        phase.value.val).name := by
  let entry := saved.products.get index
  let target := saved.products.owner index
  let originalInput := CoherentNamed.ofApproximation entry.output.val.toApproximation
  let actualInput := CoherentNamed.ofApproximation (roots.parameter index).toApproximation
  let multiplier := CoherentNamed.ofApproximation phase.factor.val.toApproximation
  have outputRead : entry.output.val = (roots.outputs.get index).val :=
    entry.output.property.trans (roots.outputs.get index).property.symm
  let sourceRead := paidOutput roots index entry.output.val outputRead
  let targetPaid := selectedPaidOutput roots phase.factor.val saved.products index entry
  have originals := Congruence.coherentMul_respects
    originalInput actualInput multiplier phase.value.val sourceRead phase.equivalent
  have selected : NamedEquivalent
      (CoherentNamed.ofApproximation (roots.parameter target).toApproximation).name
      (CoherentNamed.mul actualInput phase.value.val).name :=
    targetPaid.symm.trans (entry.named.symm.trans originals)
  exact selected.transport
    (congrArg (fun selected : Fin roots.degree.val.value =>
      (CoherentNamed.ofApproximation (roots.parameter selected).toApproximation).name) (saved.forward index).symm) rfl

end PhaseProducts

end ParameterRoots

end Parameters

end ComponentCoordinates.ReciprocalPreparation.OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
