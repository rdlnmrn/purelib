module

import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Target.UnitEquivalence
public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.TargetUnitEquivalence.Reference
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
public import Purelib.Curves.Superelliptic.Charts.Infinity.Map.SourceInput
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.AffineEntries
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Process.Apart.Possible

/-! # The signed bottom-right point's stored affine names in its matched infinity source -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.BottomRightSelection

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {cache : Prepared.SourceOutputs.ToEnd lower} {index : Fin curve.rootDegree.value}
  {normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index}
  {samplerStart bankStart : Nat}

/-- Compare both affine names using the same original parameter and unit comparisons. -/
private def compareAffineImages (curve : Curve sheets) (first second : GeometricApproximation)
    (firstApart : PossibleApart (CoherentNamed.ofApproximation first.toApproximation).name.process)
    (secondApart : PossibleApart (CoherentNamed.ofApproximation second.toApproximation).name.process)
    (firstUnit secondUnit : CoherentNamed) (units : NamedEquivalent firstUnit.name secondUnit.name)
    (same : first = second) :
    let left := imageOfParameter curve (first.prepared firstApart) (first.preparedApart firstApart) firstUnit
    let right := imageOfParameter curve (second.prepared secondApart) (second.preparedApart secondApart) secondUnit
    NamedEquivalent left.1.name right.1.name × NamedEquivalent left.2.name right.2.name := by
  let parameterName := fun input : GeometricApproximation =>
    (CoherentNamed.ofApproximation input.toApproximation).name
  let left := first.prepared firstApart
  let right := second.prepared secondApart
  let leftApart := first.preparedApart firstApart
  let rightApart := second.preparedApart secondApart
  let one := CoherentNamed.Coherence.exact 1
  have parameters := NamedEquivalent.transport rfl (congrArg parameterName same)
    (NamedEquivalent.refl (parameterName first))
  let denominator := (first.preparedEquivalent firstApart).symm.trans
    (parameters.trans (second.preparedEquivalent secondApart))
  exact ⟨CoherentNamed.divPower.respects one one left right leftApart rightApart
      (NamedEquivalent.refl one.name) denominator curve.infinityBasePower,
    CoherentNamed.divPower.respects firstUnit secondUnit left right leftApart rightApart
      units denominator curve.infinityRootPower⟩

/-- Both stored signed image names agree with the actual original source query at the selected root.

The signed point's own parameter, inverse cache and apartness supply the
original images. The selected root identifies its full parameter program,
and the shared winding-owner comparison identifies the two saved units.
-/
public def target_images_equivalent
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart)
    (component : Fin prepared.components.components.length)
    {inside : ∀ stage,
      (curve.infinityInverseCoordinates (ComponentCoordinates.baseOwner prepared component)).box.Contains
        (selection.targetReference.sample stage)}
    (sourceCache : SourceInput curve (ComponentCoordinates.baseOwner prepared component)
      selection.targetReference inside) :
    let entry := (selection.targetPayment component).values.endpoints.val.2
    NamedEquivalent entry.image.1.name sourceCache.images.1.name ×
      NamedEquivalent entry.image.2.name sourceCache.images.2.name := by
  let reference := selection.targetReference
  let entry := (selection.targetPayment component).values.endpoints.val.2
  let position := entry.position.val
  let native := ComponentPoint.Roots.nativeIndex entry.roots position.1 position.2
  let incoming := ComponentPoint.Inputs.parameter entry.inputs native
  let apart := ComponentPoint.Inputs.apart entry.inputs native
  let unit := ComponentPoint.Inputs.get entry.inputs position.1 position.2
  have same : incoming = reference := selection.target_parameter_eq component
  let units := selection.target_unit_equivalent component sourceCache.1
  have imageRead : entry.image = charts.image position.1 incoming unit apart := entry.selected_image_eq
  let compared := compareAffineImages curve incoming reference apart sourceCache.2
    unit.value sourceCache.1.value units same
  exact ⟨(compared.1.trans (preparedBase_equivalent curve reference sourceCache.2)).transport
      (congrArg (fun names : CoherentNamed × CoherentNamed => names.1.name) imageRead.symm) rfl,
    (compared.2.trans (valueSamples_equivalent curve reference sourceCache.2 sourceCache.1.geometric)).transport
      (congrArg (fun names : CoherentNamed × CoherentNamed => names.2.name) imageRead.symm) rfl⟩

end SourcePayments.Radial.BottomRightSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
