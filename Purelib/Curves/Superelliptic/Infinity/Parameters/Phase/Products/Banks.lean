module

public import Purelib.Curves.Superelliptic.Infinity.Parameters.Phase.Circuit

import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products.Unit
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop.Preparation
import Purelib.Approximation.Gaussian.Geometric.Power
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

/-- Read one original component position at the same actual parameter-root index.

Only the retained two dimension equalities change the bound. The scalar
index remains unchanged; this is not a cyclic-order or phase-action claim.
-/
@[expose] def positionOfIndex (roots : payment.ParameterRoots point outside requested)
    (component : Fin prepared.components.components.length) (index : Fin roots.degree.val.value) :
    Fin (prepared.components.component component).2.labels.length :=
  Fin.cast (prepared.components.component_length component).symm (Fin.cast roots.degree.property index)

/-- Reading the native index after the original component-position transport returns the same index. -/
theorem nativeIndex_positionOfIndex (roots : payment.ParameterRoots point outside requested)
    (component : Fin prepared.components.components.length) (index : Fin roots.degree.val.value) :
    roots.nativeIndex component (roots.positionOfIndex component index) = index := Fin.ext rfl

/-- Original component positions are unchanged by their same native-index round trip. -/
theorem positionOfIndex_nativeIndex (roots : payment.ParameterRoots point outside requested)
    (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) :
    roots.positionOfIndex component (roots.nativeIndex component position) = position := Fin.ext rfl

/-- Products and both numerical maps of the actual phase action on the same parameter-root frame.

The phase is the supplied retained divisor power of the original m-circuit.
The result uses the existing original Products and Bijection.Values owners;
its equality ties each selected owner to the stored raw permutation.
-/
abbrev PhaseProducts (phase : ParameterPhase prepared) (roots : payment.ParameterRoots point outside requested) :=
  (products : Prepared.Products roots.frame roots.family phase.factor.val) ×
    (original : Bijection roots.degree.val.value roots.degree.val.value) ×
      {_values : Bijection.Values original // ∀ index, original.forward index = products.owner index}

/-- Materialize actual root-by-phase selections and both inverse maps from the supplied original caches.

The phase factor, frame, Family, output bank and degree are retained values
before the structural product traversal. No isolation, Family or root
output preparation is rerun, and no finite index is declared a successor.
-/
def preparePhaseProducts (phase : ParameterPhase prepared)
    (roots : payment.ParameterRoots point outside requested) : PhaseProducts phase roots := by
  let parameter := point⁻¹
  let actualDegree := roots.degree.val
  let actualFrame := roots.frame
  let actualFamily := roots.family
  let actualOutputs := roots.outputs
  let factor := phase.factor.val
  have unit : Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.toApproximation)
      actualDegree.value 1 :=
    Eq.mpr (congrArg (fun count : Nat =>
      Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation factor.toApproximation) count 1)
        roots.degree.property) phase.unit
  let products := Prepared.Products.ofOutputs (parameter := parameter) (degree := actualDegree)
    (degreeTwo := roots.degreeTwo) actualFrame actualFamily actualOutputs factor unit
  let matching := products.prepareMatching actualOutputs unit
  exact ⟨products, matching⟩

namespace PhaseProducts

variable {phase : ParameterPhase prepared} {roots : payment.ParameterRoots point outside requested}

/-- Read the same complete original product bank without selecting or multiplying again. -/
@[expose] def products (saved : PhaseProducts phase roots) :
    Prepared.Products roots.frame roots.family phase.factor.val := saved.1

/-- Read the raw completed original owner permutation retained before its direction vectors. -/
@[expose] def original (saved : PhaseProducts phase roots) :
    Bijection roots.degree.val.value roots.degree.val.value := saved.2.1

/-- Read both actual numerical direction vectors of the same original selected permutation. -/
@[expose] def values (saved : PhaseProducts phase roots) : Bijection.Values saved.original := saved.2.2.val

/-- Read the actual phase action from those same stored forward and backward vectors. -/
@[expose] def matching (saved : PhaseProducts phase roots) :
    Bijection roots.degree.val.value roots.degree.val.value := saved.values.toBijection saved.original

/-- Every cached forward action reads the same stored product selection's original owner index. -/
theorem forward (saved : PhaseProducts phase roots) (index : Fin roots.degree.val.value) :
    saved.matching.forward index = saved.products.owner index :=
  (Bijection.Values.toBijection_forward saved.original saved.values index).trans
    ((saved.values.forward_eq index).trans (saved.2.2.property index))

/-- Keep the same original component and read its actual product-selected parameter position. -/
@[expose] def target (saved : PhaseProducts phase roots) (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) :
    Fin (prepared.components.component component).2.labels.length :=
  roots.positionOfIndex component (saved.matching.forward (roots.nativeIndex component position))

/-- The target position reads the actual stored phase permutation, not a stipulated cyclic successor. -/
theorem target_nativeIndex (saved : PhaseProducts phase roots) (component : Fin prepared.components.components.length)
    (position : Fin (prepared.components.component component).2.labels.length) :
    roots.nativeIndex component (saved.target component position) =
      saved.matching.forward (roots.nativeIndex component position) :=
  roots.nativeIndex_positionOfIndex component _

end PhaseProducts

end ParameterRoots

end Parameters

end ComponentCoordinates.ReciprocalPreparation.OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
