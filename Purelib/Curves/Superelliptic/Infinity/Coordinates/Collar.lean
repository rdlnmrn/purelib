module

public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar
public import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.ExactPoint
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.SharedInput
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power

/-!
# The component inverse and original infinity collar at an exact parameter
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Sequence.Equivalence (approximationEquivalentOfSamplesEq)
open Purelib.Approximation.Gaussian.Sequence.Name.Equivalence (approximationEquivalent_toNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}

/-- The actual component and collar unit programs agree at their common exact parameter.

The retained product matching selects the collar's original root owner.
The two coordinate preparations then use the shared winding-box comparison
on their actual inverse caches at the supplied collar point.
-/
public def exact_collar_unit_equivalent (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    {boundary : Boundary curve (baseOwner prepared component)} (collar : Boundary.Collar boundary)
    (strip : Fin 4) (point : Canonical)
    (componentInside : (charts.coordinates component).box.Contains point)
    (collarInside : (collar.box strip).Contains point)
    (componentUnit : (charts.coordinates component).Progressive (GeometricApproximation.exact point)
      (fun _ => componentInside))
    (collarUnit : collar.Prepared strip (GeometricApproximation.exact point) (fun _ => collarInside)) :
    NamedEquivalent componentUnit.value.name collarUnit.1.value.name :=
  Progressive.exact_equivalent_of_shared_source_box (charts.coordinates component) boundary.bank point
    componentInside (collar.bank_inside strip collarInside) componentUnit collarUnit.1
    (charts.realization_infinity_source_box component)

/-- Apply the affine powers to the original unit and input names.

Each supplied cache retains its own division certificate. Agreement of
unit names and of the two preparations of the same input allows the two
affine powers to be compared with those certificates.
-/
private def collarImages_of_unit (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    {boundary : Boundary curve (baseOwner prepared component)} (collar : Boundary.Collar boundary)
    (strip : Fin 4) (input : GeometricApproximation)
    {componentInside : ∀ index, (charts.coordinates component).box.Contains (input.sample index)}
    {collarInside : ∀ index, (collar.box strip).Contains (input.sample index)}
    (componentUnit : (charts.coordinates component).Progressive input componentInside)
    (componentApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (collarUnit : collar.Prepared strip input collarInside)
    (compared : NamedEquivalent componentUnit.value.name collarUnit.1.value.name) :
    let image := charts.image component input componentUnit componentApart
    NamedEquivalent image.1.name collarUnit.base.name × NamedEquivalent image.2.name collarUnit.value.name := by
  let first := input.prepared componentApart
  let second := input.prepared collarUnit.apart
  let firstApart := input.preparedApart componentApart
  let secondApart := input.preparedApart collarUnit.apart
  have parameter : NamedEquivalent first.name second.name :=
    (input.preparedEquivalent componentApart).symm.trans (input.preparedEquivalent collarUnit.apart)
  have unitValue : collarUnit.coordinate.value = collarUnit.1.value :=
    Progressive.castCoordinates_value boundary.bank_eq collarUnit.1
  have unit : NamedEquivalent componentUnit.value.name collarUnit.coordinate.value.name :=
    compared.transport rfl (congrArg CoherentNamed.name unitValue.symm)
  let componentBase := progressiveBaseSamples curve input componentApart
  let collarBase := progressiveBaseSamples curve input collarUnit.apart
  have samples := approximationEquivalentOfSamplesEq
    componentBase.toApproximation collarBase.toApproximation (fun _ => rfl)
  exact ⟨(preparedBase_equivalent curve input componentApart).trans
      (approximationEquivalent_toNamed samples),
    (CoherentNamed.divPower.respects componentUnit.value collarUnit.coordinate.value first second firstApart secondApart
      unit parameter curve.infinityRootPower).trans
      (valueSamples_equivalent curve input collarUnit.apart collarUnit.coordinate.geometric)⟩

/-- Both retained affine images agree at their common exact parameter in the original collar.

Each input keeps its own division certificate. The unit comparison uses
both original caches, and the common exact parameter supplies agreement
of the two retained denominators for the primitive affine powers.
-/
public def exact_collar_images_equivalent (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    {boundary : Boundary curve (baseOwner prepared component)} (collar : Boundary.Collar boundary)
    (strip : Fin 4) (point : Canonical)
    (componentInside : (charts.coordinates component).box.Contains point)
    (collarInside : (collar.box strip).Contains point)
    (componentUnit : (charts.coordinates component).Progressive (GeometricApproximation.exact point)
      (fun _ => componentInside))
    (componentApart : PossibleApart
      (CoherentNamed.ofApproximation (GeometricApproximation.exact point).toApproximation).name.process)
    (collarUnit : collar.Prepared strip (GeometricApproximation.exact point) (fun _ => collarInside)) :
    let image := charts.image component (GeometricApproximation.exact point) componentUnit componentApart
    NamedEquivalent image.1.name collarUnit.base.name × NamedEquivalent image.2.name collarUnit.value.name := by
  let compared := charts.exact_collar_unit_equivalent component collar strip point
    componentInside collarInside componentUnit collarUnit
  exact collarImages_of_unit charts component collar strip (GeometricApproximation.exact point)
    componentUnit componentApart collarUnit compared

/-- The original component and collar unit programs agree on their shared moving input.

The matched leading-root occurrence supplies the initial winding box.
Both original inverse families keep their own sampled input containment
and residual payments over the same supplied parameter program.
-/
public def collar_unit_equivalent (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    {boundary : Boundary curve (baseOwner prepared component)} (collar : Boundary.Collar boundary)
    (strip : Fin 4) (input : GeometricApproximation)
    (componentInside : ∀ index, (charts.coordinates component).box.Contains (input.sample index))
    (collarInside : ∀ index, (collar.box strip).Contains (input.sample index))
    (componentUnit : (charts.coordinates component).Progressive input componentInside)
    (collarUnit : collar.Prepared strip input collarInside) :
    NamedEquivalent componentUnit.value.name collarUnit.1.value.name :=
  Progressive.equivalent_of_shared_input (charts.coordinates component) boundary.bank input
    componentInside (fun index => collar.bank_inside strip (collarInside index)) componentUnit collarUnit.1
    (charts.realization_infinity_source_box component)

/-- Both affine image programs agree on the same moving input in the component and collar banks.

The same-parameter unit comparison uses both original inverse caches at
actual stages. Their displayed affine images use the input program and
both original division certificates at the primitive infinity powers.
-/
public def collar_images_equivalent (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length)
    {boundary : Boundary curve (baseOwner prepared component)} (collar : Boundary.Collar boundary)
    (strip : Fin 4) (input : GeometricApproximation)
    (componentInside : ∀ index, (charts.coordinates component).box.Contains (input.sample index))
    (collarInside : ∀ index, (collar.box strip).Contains (input.sample index))
    (componentUnit : (charts.coordinates component).Progressive input componentInside)
    (componentApart : PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (collarUnit : collar.Prepared strip input collarInside) :
    let image := charts.image component input componentUnit componentApart
    NamedEquivalent image.1.name collarUnit.base.name × NamedEquivalent image.2.name collarUnit.value.name :=
  let compared := charts.collar_unit_equivalent component collar strip input componentInside collarInside
    componentUnit collarUnit
  collarImages_of_unit charts component collar strip input componentUnit componentApart collarUnit compared

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
