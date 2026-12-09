module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.DividedTarget
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.SelectionUnit.Position
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming.EndpointPositions
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming.TargetSelection
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Power

/-! # The original signed owner selected by the divided bottom-right product -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments.Radial.DividedBottomRightTarget

namespace Selection

/-- Invert the original target table and incoming word at the selected full component position. -/
private def locateTargetSheet (payments : SourcePayments saved initial requested)
    (source : Fin saved.sources.positions.length) (position : Position prepared.components.decomposition) :
    {origin : Fin sheets //
      (atIncoming payments payments.incoming origin source).values.endpoints.val.2.position.val = position} := by
  let localSheet := targetTableSheet payments payments.endpoints source position
  let incoming := payments.incoming.values source
  let origin := incoming.backward localSheet
  have original := (atIncoming_target_position payments payments.endpoints payments.incoming source origin).1
  have same : incoming.forward origin = localSheet := incoming.forward_backward localSheet
  exact ⟨origin, original.trans
    ((congrArg (targetTablePosition payments payments.endpoints source) same).trans
      (targetTablePosition_tableSheet payments payments.endpoints source position))⟩

set_option genInjectivity false in
/-- The paid higher-root selection and the exact original signed target in its retained component. -/
public structure Higher (payments : SourcePayments saved initial requested)
    (source : Fin saved.sources.positions.length) (component : Fin prepared.components.components.length)
    (header : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last)
    (product : CoherentNamed) (programStart rootStart : Nat) where
  /-- The geometric approximation formed from the divided product name. -/
  sampler : {value : GeometricApproximation // value = GeometricApproximation.ofNamed product.name}
  /-- The localization selection of the sampler in the retained target header. -/
  selection : header.Selection sampler.val
  /-- The paid sample floor bounding the selected sampler from below. -/
  floor : ComponentPoint.CacheHeader.Selection.PaidSampleFloor header sampler.val selection programStart rootStart
  /-- The incoming sheet whose stored target position matches the selected native position. -/
  origin : {origin : Fin sheets //
    (atIncoming payments payments.incoming origin source).values.endpoints.val.2.position.val =
      (⟨component, selection.nativePosition component⟩ : Position prepared.components.decomposition)}

set_option cleanup.letToHave false in
/-- Localize and pay a product in the supplied original higher-root target header.

The actual header provides the localization and original parameter root.
The incoming sheet is recovered from the original target table using that
native index in the same supplied component.
-/
public def prepareHigher (payments : SourcePayments saved initial requested)
    (source : Fin saved.sources.positions.length) (component : Fin prepared.components.components.length)
    (header : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last)
    (product : CoherentNamed)
    (equation : Provenance.Power.PowerIdentity product curve.infinityBasePower header.point.val⁻¹)
    (higherPower : 2 ≤ curve.infinityBasePower) (programStart rootStart : Nat) :
    Higher payments source component header product programStart rootStart := by
  let sampler := GeometricApproximation.ofNamed product.name
  have sampled := Provenance.Power.PowerIdentity.transport
    (second := CoherentNamed.ofApproximation sampler.toApproximation) equation
    (GeometricApproximation.ofNamed_equivalent product.name)
  let selection := header.select higherPower sampler sampled
  let floor := ComponentPoint.CacheHeader.Selection.prepareSampleFloor header sampler selection programStart rootStart
  let origin := locateTargetSheet payments source ⟨component, selection.nativePosition component⟩
  exact ⟨⟨sampler, rfl⟩, selection, floor, origin⟩

/-- The original signed target and its retained parameter in a singleton infinity fibre.

The location uses the anchor component and its original first position.
Its parameter is compared with the divided product using their identical
first-power equation at the retained signed target.
-/
@[expose] public def Reciprocal (payments : SourcePayments saved initial requested)
    (source : Fin saved.sources.positions.length) (component : Fin prepared.components.components.length)
    (header : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last)
    (product : CoherentNamed) : Type _ :=
  let position : Position prepared.components.decomposition :=
    ⟨component, ⟨0, (prepared.components.component component).2.labels_positive⟩⟩
  let nativeIndex := ComponentPoint.Roots.nativeIndex header.roots position.1 position.2
  {value : Fin sheets //
    (atIncoming payments payments.incoming value source).values.endpoints.val.2.position.val = position} ×
    NamedEquivalent product.name (CoherentNamed.ofApproximation (header.parameter nativeIndex).toApproximation).name

set_option cleanup.letToHave false in
/-- Compare the original reciprocal parameter and recover its signed target sheet. -/
public def prepareReciprocal (payments : SourcePayments saved initial requested)
    (source : Fin saved.sources.positions.length) (component : Fin prepared.components.components.length)
    (header : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last)
    (product : CoherentNamed)
    (equation : Provenance.Power.PowerIdentity product curve.infinityBasePower header.point.val⁻¹)
    (one : curve.infinityBasePower = 1) :
    Reciprocal payments source component header product := by
  let position : Position prepared.components.decomposition :=
    ⟨component, ⟨0, (prepared.components.component component).2.labels_positive⟩⟩
  let nativeIndex := ComponentPoint.Roots.nativeIndex header.roots position.1 position.2
  let original := CoherentNamed.ofApproximation (header.parameter nativeIndex).toApproximation
  have productPower : Provenance.Power.PowerIdentity product 1 header.point.val⁻¹ :=
    NamedEquivalent.transport
      (congrArg (fun count : Nat => (Name.Coherent.Power.namedPower product count).name) one) rfl equation
  have originalPower : Provenance.Power.PowerIdentity original 1 header.point.val⁻¹ :=
    NamedEquivalent.transport
      (congrArg (fun count : Nat => (Name.Coherent.Power.namedPower original count).name)
        (header.degree.property.trans one))
      rfl (header.parameter_equation nativeIndex)
  let compared := (Name.Coherent.Power.namedPower_one product).symm.trans
    (productPower.trans (originalPower.symm.trans (Name.Coherent.Power.namedPower_one original)))
  exact ⟨locateTargetSheet payments source position, compared⟩

end Selection
end SourcePayments.Radial.DividedBottomRightTarget
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
